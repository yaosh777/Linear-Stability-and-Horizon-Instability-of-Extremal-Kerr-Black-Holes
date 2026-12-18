import ExtremalKerr

/-! Inspect the solution class, the mode suprema, the induced norms and the
axioms of the projection and estimates used in Theorem 2. -/

#print ExtremalKerr.Solves
#print ExtremalKerr.Localized
#print ExtremalKerr.Point
#print ExtremalKerr.sizeAt
#print ExtremalKerr.modeSup
#print ExtremalKerr.projectedDatum
#print ExtremalKerr.inducedCauchySobolevNorm
#print ExtremalKerr.inducedCauchySobolevNorm₄

#check ExtremalKerr.Solves.projected
#check ExtremalKerr.Solves.mode_cauchySobolev_bound
#check ExtremalKerr.Solves.closed_cauchySobolev_bound
#check ExtremalKerr.inducedCauchySobolevNorm_le_order_four
#check ExtremalKerr.Solves.absolute_azimuthal_cauchy_bounds

#print axioms ExtremalKerr.Solves.projected
#print axioms ExtremalKerr.Solves.mode_cauchySobolev_bound
#print axioms ExtremalKerr.Solves.closed_cauchySobolev_bound
#print axioms ExtremalKerr.inducedCauchySobolevNorm_le_order_four
#print axioms ExtremalKerr.Solves.absolute_azimuthal_cauchy_bounds
