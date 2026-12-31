# Use the installed Lean compiler and a prebuilt Mathlib with the same toolchain.
[CmdletBinding()]
param(
    [Parameter(Mandatory = $true)][string] $MathlibRoot,
    [string] $LeanBin,
    [ValidateRange(1, 32)][int] $Jobs = 2
)

$ErrorActionPreference = 'Stop'
$mathlib = (Resolve-Path -LiteralPath $MathlibRoot).Path
$toolchain = (Get-Content -LiteralPath (Join-Path $PSScriptRoot 'lean-toolchain') -Raw).Trim()
if ((Get-Content -LiteralPath (Join-Path $mathlib 'lean-toolchain') -Raw).Trim() -ne $toolchain) {
    throw "Mathlib must use $toolchain"
}
if ($LeanBin) {
    $compiler = (Resolve-Path -LiteralPath (Join-Path $LeanBin 'lean.exe')).Path
} else {
    $compiler = (Get-Command lean.exe -CommandType Application).Source
}
$paths = @((Resolve-Path -LiteralPath (Join-Path $mathlib '.lake/build/lib/lean')).Path)
$paths += Get-ChildItem -LiteralPath (Join-Path $mathlib '.lake/packages') -Directory |
    ForEach-Object { Join-Path $_.FullName '.lake/build/lib/lean' }

# Follow the local imports from the entry point. Compile a module only after
# all of its direct dependencies have finished successfully.
$dependencies = @{}
$queue = [Collections.Generic.Queue[string]]::new()
$queue.Enqueue('ExtremalKerr')
while ($queue.Count -gt 0) {
    $name = $queue.Dequeue()
    if ($dependencies.ContainsKey($name)) { continue }
    $source = [IO.File]::ReadAllText((Join-Path $PSScriptRoot "$name.lean"))
    $imports = [regex]::Matches($source, '(?m)^import ExtremalKerr\.([A-Za-z0-9_]+)')
    $dependencies[$name] = @($imports | ForEach-Object { "ExtremalKerr/" + $_.Groups[1].Value })
    foreach ($dependency in $dependencies[$name]) { $queue.Enqueue($dependency) }
}
$modules = @(Get-ChildItem -LiteralPath (Join-Path $PSScriptRoot 'ExtremalKerr') -File -Filter '*.lean')
if ($modules.Count + 1 -ne $dependencies.Count) { throw 'Unreachable local module' }

$previousPath = $env:LEAN_PATH
$tempRoot = (Resolve-Path -LiteralPath ([IO.Path]::GetTempPath())).Path
$work = Join-Path $tempRoot ('kerr-boundedness-' + [Guid]::NewGuid().ToString('N'))
$build = New-Item -ItemType Directory -Path $work
$running = @{}
$done = @{}
$retried = @{}
Push-Location -LiteralPath $PSScriptRoot
try {
    $null = New-Item -ItemType Directory -Path (Join-Path $work 'ExtremalKerr')
    $env:LEAN_PATH = (@($work) + $paths) -join [IO.Path]::PathSeparator
    $version = & $compiler --version
    if ($LASTEXITCODE -ne 0 -or $version -notlike ("Lean (version " + ($toolchain -split ':v')[-1] + ",*")) {
        throw "Expected $toolchain. Found $version"
    }
    Write-Host "$version. Building $($modules.Count) modules and the entry point."
    $pending = [Collections.Generic.List[string]]::new()
    # Prefer the modules with the longest remaining chain to the entry point.
    $height = @{ ExtremalKerr = 0 }
    $queue.Enqueue('ExtremalKerr')
    while ($queue.Count -gt 0) {
        $parent = $queue.Dequeue()
        foreach ($child in $dependencies[$parent]) {
            $level = $height[$parent] + 1
            if ($level -gt $dependencies.Count) { throw 'Cycle in local imports' }
            if (!$height.ContainsKey($child) -or $height[$child] -lt $level) {
                $height[$child] = $level
                $queue.Enqueue($child)
            }
        }
    }
    foreach ($name in ($dependencies.Keys | Sort-Object @{Expression = { $height[$_] }; Descending = $true}, @{Expression = { $_ }})) { $pending.Add($name) }
    $limit = $Jobs
    $lastFailure = [datetime]::MinValue
    while ($done.Count -lt $dependencies.Count) {
        if ($Jobs -lt $limit -and ([datetime]::Now - $lastFailure).TotalMinutes -gt 2) {
            $Jobs += 1
            $lastFailure = [datetime]::Now
        }
        foreach ($name in @($pending.ToArray())) {
            if ($running.Count -ge $Jobs) { break }
            $ready = $true
            foreach ($dep in $dependencies[$name]) {
                if (!$done.ContainsKey($dep)) { $ready = $false; break }
            }
            if (!$ready) { continue }
            $output = Join-Path $work "$name.olean"
            $arguments = @('-j2', '-o', ('"' + $output + '"'), "$name.lean")
            $running[$name] = Start-Process -FilePath $compiler -ArgumentList $arguments -WindowStyle Hidden -PassThru -WorkingDirectory $PSScriptRoot -RedirectStandardOutput "$output.out" -RedirectStandardError "$output.err"
            $null = $pending.Remove($name)
        }
        if (!$running.Count) { throw 'Cycle in local imports' }
        Start-Sleep -Milliseconds 250
        foreach ($name in @($running.Keys)) {
            $process = $running[$name]
            if (!$process.HasExited) { continue }
            $process.WaitForExit()
            $output = Join-Path $work "$name.olean"
            # Memory pressure can make Lean fail to map an existing Mathlib file.
            # Keep successful dependencies and retry transient memory failures with fewer workers.
            if ($process.ExitCode -ne 0 -and [int]$retried[$name] -lt 8 -and
                ($process.ExitCode -in @(-1073741801, -1073741502, -1073741455) -or
                (Select-String -LiteralPath @("$output.out", "$output.err") -Pattern 'failed to read file|out of memory|failed to allocate|not enough memory|paging file' -Quiet))) {
                $retried[$name] = 1 + [int]$retried[$name]
                $lastFailure = [datetime]::Now
                if ($Jobs -eq 1) { Start-Sleep -Seconds 12 }
                $Jobs = [Math]::Max(1, $Jobs - 1)
                Write-Warning "Retrying $name with $Jobs worker(s) after a file or memory error."
                $pending.Add($name)
                $running.Remove($name)
                $process.Dispose()
                continue
            }
            foreach ($log in @("$output.out", "$output.err")) {
                if ((Get-Item -LiteralPath $log).Length) { Get-Content -LiteralPath $log -Encoding UTF8 }
            }
            if ($process.ExitCode -ne 0 -or !(Test-Path -LiteralPath $output -PathType Leaf)) {
                throw "Lean failed in $name"
            }
            $done[$name] = $true
            $running.Remove($name)
            $process.Dispose()
            if ($done.Count % 10 -eq 0 -or $name -eq 'ExtremalKerr') {
                Write-Host "$($done.Count)/$($dependencies.Count) $name"
            }
        }
    }
    & $compiler -j2 'Audit.lean'
    if ($LASTEXITCODE -ne 0) { throw 'Lean failed in Audit.lean' }
    Write-Host 'All modules, both theorems and the axiom audit passed.'
} finally {
    foreach ($process in $running.Values) { $process.WaitForExit(); $process.Dispose() }
    Pop-Location
    $env:LEAN_PATH = $previousPath
    $target = (Resolve-Path -LiteralPath $build.FullName).Path
    if ($target -ne [IO.Path]::GetFullPath($work) -or
        (Split-Path -Leaf $target) -notmatch '^kerr-boundedness-[0-9a-f]{32}$' -or
        (Get-Item -LiteralPath $target).Attributes.HasFlag([IO.FileAttributes]::ReparsePoint)) {
        throw "Unexpected build directory $target"
    }
    # Remove only products of this invocation, then the two empty directories.
    $moduleDir = Join-Path $target 'ExtremalKerr'
    if ((Get-Item -LiteralPath $moduleDir).Attributes.HasFlag([IO.FileAttributes]::ReparsePoint)) {
        throw "Unexpected module directory $moduleDir"
    }
    foreach ($name in $dependencies.Keys) {
        foreach ($suffix in @('.olean', '.olean.out', '.olean.err', '.olean.private', '.olean.server', '.ir')) {
            $product = Join-Path $target ($name + $suffix)
            if (Test-Path -LiteralPath $product -PathType Leaf) { Remove-Item -LiteralPath $product -Force }
        }
    }
    [IO.Directory]::Delete($moduleDir, $false)
    [IO.Directory]::Delete($target, $false)
}
