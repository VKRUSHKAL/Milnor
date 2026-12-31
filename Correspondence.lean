import Correspondence.Application
import Correspondence.Curve
import Correspondence.OrientationCheck
import Correspondence.Table
import Correspondence.Tetrahedron

/-!
Independent comparisons and their applications to the main theorem.
The signed input equivalence in SignedInputs and the equivalences in
Statements are proved before the main theorem is imported.
-/
#print axioms SurfaceCheck.filling_iff_rank
#print axioms SignedInputs.inputs_iff
#print axioms SignedInputs.code_iff_signed
#print axioms SignedInputs.signed_iff_proper
#print axioms OrientationCheck.positive
#print axioms OrientationCheck.boundary_frame
#print axioms OrientationCheck.outside_end
#print axioms MarkedEnds.exact_iff
#print axioms MarkedEnds.proper_signed_bound
