import Positive.Exchange
import Positive.Wiring
import Positive.Connected

/-!
# Read a complete smoothing from the labels on the cuts
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Positive.Resolution
open SaddlePath

variable {X : Page} {R : Resolution X} {s : X.State} {u : X.Signs}
namespace Wiring

variable (W : Wiring R)

/-- Recover the complete smoothing labels from complementary ends. -/
def recover (x : Word W.I) : R.L := W.encode.symm (read x)

@[simp] theorem recover_diag (z : R.L) : W.recover (diag (W.encode z)) = z := by
  simp [recover]

theorem recover_ok {x : Word W.I} {a : R.Inside} (hx : Complementary x) :
    W.allowed s u a x ↔ R.accepts (W.recover x) s (a,u) := by
  unfold allowed recover
  rw [← W.agree,W.encode.apply_symm_apply,restore hx]

end Wiring
end Positive.Resolution
