import ExtremalKerr

/-! Inspect the Cauchy hypotheses, the set defining the supremum, and the proof dependencies. -/

#print ExtremalKerr.Solves
#print ExtremalKerr.Localized
#print ExtremalKerr.exteriorValues
#print ExtremalKerr.AbsoluteBound

#check ExtremalKerr.scalar_frame_exterior_bound
#check ExtremalKerr.Solves.closed_uniform_bound
#check ExtremalKerr.Solves.exterior_uniform_bound
#check ExtremalKerr.Solves.uniform_bound_away_from_horizon

#print axioms ExtremalKerr.scalar_frame_exterior_bound
#print axioms ExtremalKerr.Solves.closed_uniform_bound
#print axioms ExtremalKerr.Solves.exterior_uniform_bound
#print axioms ExtremalKerr.Solves.uniform_bound_away_from_horizon
