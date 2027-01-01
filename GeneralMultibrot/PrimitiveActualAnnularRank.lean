/-
SPDX-License-Identifier: Apache-2.0
A genuine bounded round annulus is homeomorphic to a punctured disk
by radial rescaling. Its actual fundamental group has one generator.
-/
module
public import GeneralMultibrot.PrimitiveHomologyFullHole
public import GeneralMultibrot.CanonicalFullContinuumExterior

@[expose] public section
open Set Function Topology Metric Complex
open GeneralMultibrot.RouteOrder GeneralMultibrot.RoutePunct
open scoped Classical
namespace GeneralMultibrot.PrimitiveActualAnnularRank
noncomputable section
set_option maxHeartbeats 2500000

def A (R : ℝ) : Set ℂ := {z | 1<‖z‖∧‖z‖<R}
abbrev D : Set ℂ := ball (0:ℂ) 1\{0}

variable {R : ℝ} (hR : 1<R)
include hR in
lemma Rsub_pos : 0<R-1 := sub_pos.2 hR

def f (w : D) : ℂ := ((1+(R-1)*‖(w:ℂ)‖)/‖(w:ℂ)‖) • (w:ℂ)
def g (z : A R) : ℂ := (((‖(z:ℂ)‖-1)/(R-1))/‖(z:ℂ)‖) • (z:ℂ)

lemma wn (w : D) : 0<‖(w:ℂ)‖ := norm_pos_iff.2 w.2.2
lemma wlt (w : D) : ‖(w:ℂ)‖<1 := mem_ball_zero_iff.1 w.2.1

include hR in
lemma fnorm (w : D) : ‖f (R:=R) w‖=1+(R-1)*‖(w:ℂ)‖ := by
  have hp : 0<1+(R-1)*‖(w:ℂ)‖:=by positivity
  have hq := div_pos hp (wn w)
  rw [f,norm_smul,Real.norm_of_nonneg hq.le,div_mul_cancel₀ _ (wn w).ne']

include hR in
lemma gnorm (z : A R) : ‖g z‖=(‖(z:ℂ)‖-1)/(R-1) := by
  have hp : 0<‖(z:ℂ)‖-1 := sub_pos.2 z.2.1
  have hq : 0<‖(z:ℂ)‖ := by linarith [z.2.1]
  rw [g,norm_smul,Real.norm_of_nonneg (div_pos (div_pos hp (Rsub_pos hR)) hq).le,div_mul_cancel₀ _ hq.ne']

include hR in
lemma fm (w : D) : f (R:=R) w∈A R := by
  change 1<‖f (R:=R) w‖∧‖f (R:=R) w‖<R
  rw [fnorm hR]
  constructor
  · nlinarith [mul_pos (Rsub_pos hR) (wn w)]
  · nlinarith [mul_lt_mul_of_pos_left (wlt w) (Rsub_pos hR)]

include hR in
lemma gm (z : A R) : g z∈D := by
  have hp : 0<(‖(z:ℂ)‖-1)/(R-1) := div_pos (sub_pos.2 z.2.1) (Rsub_pos hR)
  refine ⟨mem_ball_zero_iff.2 ?_,?_⟩
  · rw [gnorm hR]
    exact (div_lt_iff₀ (Rsub_pos hR)).2 (by linarith [z.2.2])
  · exact norm_pos_iff.1 (by rw [gnorm hR];exact hp)

include hR in
lemma gf (w : D) : g ⟨f (R:=R) w,fm hR w⟩=w.val := by
  have hf := fnorm hR w
  have hnf : ‖f (R:=R) w‖≠0 := by rw [hf];positivity
  unfold g
  change (((‖f (R:=R) w‖-1)/(R-1))/‖f (R:=R) w‖) • f (R:=R) w=w.val
  rw [hf,f,smul_smul]
  have he : (((1+(R-1)*‖(w:ℂ)‖-1)/(R-1))/(1+(R-1)*‖(w:ℂ)‖))*
        ((1+(R-1)*‖(w:ℂ)‖)/‖(w:ℂ)‖)=1 := by
    rw [hf] at hnf
    field_simp [(Rsub_pos hR).ne',(wn w).ne',hnf]
    <;> ring
  rw [he,one_smul]

include hR in
lemma fg (z : A R) : f (R:=R) ⟨g z,gm hR z⟩=z.val := by
  have hg := gnorm hR z
  have hng : ‖g z‖≠0 := by rw [hg];exact (div_pos (sub_pos.2 z.2.1) (Rsub_pos hR)).ne'
  have hzn : ‖(z:ℂ)‖≠0 := by linarith [z.2.1]
  unfold f
  change ((1+(R-1)*‖g z‖)/‖g z‖) • g z=z.val
  rw [hg,g,smul_smul]
  have he : ((1+(R-1)*((‖(z:ℂ)‖-1)/(R-1)))/((‖(z:ℂ)‖-1)/(R-1)))*
        (((‖(z:ℂ)‖-1)/(R-1))/‖(z:ℂ)‖)=1 := by
    field_simp [(Rsub_pos hR).ne',(sub_pos.2 z.2.1).ne',hzn]
    <;> ring
  rw [he,one_smul]

include hR in
/-- Exact radial homeomorphism of the actual round annulus onto the
round punctured open disk. -/
def annularHomeo : D≃ₜ A R where
  toFun w := ⟨f w,fm hR w⟩
  invFun z := ⟨g z,gm hR z⟩
  left_inv w := Subtype.ext (gf hR w)
  right_inv z := Subtype.ext (fg hR z)
  continuous_toFun := by
    have hn : Continuous (fun w : D=>‖(w:ℂ)‖) := continuous_subtype_val.norm
    have hc : Continuous (fun w : D=>(1+(R-1)*‖(w:ℂ)‖)/‖(w:ℂ)‖) :=
      (continuous_const.add (continuous_const.mul hn)).div hn (fun w=>(wn w).ne')
    have hf : Continuous (f (R:=R)) := hc.smul continuous_subtype_val
    exact hf.subtype_mk _
  continuous_invFun := by
    have hn : Continuous (fun z : A R=>‖(z:ℂ)‖) := continuous_subtype_val.norm
    have hc : Continuous (fun z : A R=>((‖(z:ℂ)‖-1)/(R-1))/‖(z:ℂ)‖) :=
      ((hn.sub continuous_const).div_const (R-1)).div hn (fun z=>by linarith [z.2.1])
    have hg : Continuous g := hc.smul continuous_subtype_val
    exact hg.subtype_mk _

include hR in
theorem annular_gen : Gen 1 ↥(A R) :=
  gen_homeo (annularHomeo hR) (gen_punct (convex_ball (0:ℂ) 1) isOpen_ball (mem_ball_self one_pos))

end
end GeneralMultibrot.PrimitiveActualAnnularRank
