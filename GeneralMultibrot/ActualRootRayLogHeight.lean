/- The actual exterior Böttcher ray parameter and logarithmic height
are identical, so the Stage D length transport uses the same ray. -/
module
public import GeneralMultibrot.ActualCrossRootWidthTransfer
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped unitInterval
open GeneralMultibrot.ActualLogRayDepth GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
namespace GeneralMultibrot.ActualMotionQuasisymmetry
def actualRayLog (u:ℂ)(h:ℝ):ℂ:=(h:ℂ)+(arg u:ℂ)*Complex.I
lemma actualRayLog_re (u:ℂ)(h:ℝ):(actualRayLog u h).re=h:=by simp [actualRayLog]
lemma actualRayLog_exp {u:ℂ}(hu:‖u‖=1)(h:ℝ):exp (actualRayLog u h)=(Real.exp h:ℂ)*u:=by
  have he:=norm_mul_exp_arg_mul_I u
  rw [hu,ofReal_one,one_mul] at he
  rw [actualRayLog,exp_add,←Complex.ofReal_exp,he]
lemma actual_rayPt_logRay {d:ℕ}(hd:2≤d){u:ℂ}(hu:‖u‖=1)(c:ℂ)(h:ℝ):
    rayPt (fun p=>globalChi d hd p.1 p.2) c u h=logRay d hd c (actualRayLog u h):=by
  rw [logRay,actualRayLog_exp hu]
  rfl
end GeneralMultibrot.ActualMotionQuasisymmetry
