/- Iteration of actual Lemma 10.6 along the physical attracting
component parameter disk. The normalized basin radius is reset at
EVERY step, not merely transported by an arbitrary plane homeomorphism. -/
module
public import GeneralMultibrot.ActualMotionCore106
public import GeneralMultibrot.ActualMotionRadialPolynomial
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory Function
open scoped Real ENNReal unitInterval
open GeneralMultibrot.Slod
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 1600000

structure BasinRayFrame where
  U:Set ℂ
  z:ℂ
  D:ClosedBasinDisc U z
  openU:IsOpen U
  complU:Uᶜ.Nonempty
  E:Set ℂ
  finiteE:E.Finite
  markE:D.Ψ 0∈E
  onlyMark:∀ b∈closedBall (0:ℂ) 1,b≠0→D.Ψ b∉E
  u:ℂ
  u_norm:‖u‖=1
  y:ℂ
  R:Path (D.Ψ u) y
  rayAvoid:∀t,R t∉E

def BasinRayFrame.path (F:BasinRayFrame):Path (F.D.Ψ ((1/2:ℝ)*F.u)) F.y:=
  (F.D.jordan.rad (q:=1/2) (by norm_num) (by norm_num) F.u_norm).trans F.R

structure BasinFrameMove (F G:BasinRayFrame)(H:ℂ≃ₜℂ):Prop where
  domain:H '' F.U=G.U
  mark:H (F.D.Ψ 0)=G.D.Ψ 0
  marks:H '' F.E=G.E
  landing:H (F.D.Ψ F.u)=G.D.Ψ G.u
  ending:H F.y=G.y
  ray:∀t,G.R t=H (F.R t)

theorem actual_basin_frame_half_step :
    ∃ C:ℝ,1≤C∧∀ (M:Motion)(s:ℂ),‖s‖≤1/2→∀F G:BasinRayFrame,
      BasinFrameMove F G (M.H s)→∀ℓ:ℝ,0≤ℓ→
      Short F.Eᶜ (ed F.E) F.path ℓ→Short G.Eᶜ (ed G.E) G.path (C*(1+ℓ)):=by
  obtain ⟨C,hC,hCore⟩:=actual_core_10_6
  refine ⟨C,hC,?_⟩
  intro M s hs F G H ℓ hℓ hF
  let R':Path (G.D.Ψ G.u) (M.H s F.y):=G.R.cast rfl H.ending
  have hR':∀t,R' t=M.H s (F.R t):=H.ray
  have h:=hCore M s hs F.openU F.complU G.openU F.D G.D H.domain
    0 0 (by norm_num) (by norm_num) H.mark F.E F.finiteE F.markE F.onlyMark
    F.u G.u F.u_norm G.u_norm H.landing F.y F.R R' hR' F.rayAvoid ℓ hℓ hF
  rw [H.marks] at h
  refine short_of_eq (γ':=G.path) ?_ h
  intro t
  unfold BasinRayFrame.path
  rw [Path.trans_apply,Path.trans_apply]
  split_ifs <;> rfl

/-- Actual chart-reset physical passage along m successive half-time maps. -/
theorem actual_basin_frame_chain :
    ∃ K:ℝ,2≤K∧∀ (F:ℕ→BasinRayFrame),
      (∀ i,∃ M:Motion,∃ s:ℂ,‖s‖≤1/2∧BasinFrameMove (F i) (F (i+1)) (M.H s))→
      ∀ℓ:ℝ,0≤ℓ→Short (F 0).Eᶜ (ed (F 0).E) (F 0).path ℓ→
      ∀ m:ℕ,Short (F m).Eᶜ (ed (F m).E) (F m).path (K^m*(1+ℓ)):=by
  obtain ⟨C,hC,hStep⟩:=actual_basin_frame_half_step
  let K:=2*C
  have hK:2≤K:=by dsimp [K];linarith
  refine ⟨K,hK,?_⟩
  intro F hMove ℓ hℓ hStart m
  induction m with
  | zero => exact hStart.mono (by simp)
  | succ i ih =>
    obtain ⟨M,s,hs,H⟩:=hMove i
    have hKi:1≤K^i:=one_le_pow₀ (by linarith)
    have hL:1≤K^i*(1+ℓ):=by nlinarith
    have h:=hStep M s hs (F i) (F (i+1)) H _ (by linarith) ih
    apply h.mono
    rw [pow_succ]
    dsimp [K] at *
    nlinarith [mul_nonneg (show 0≤C by linarith) (show 0≤(2*C)^i*(1+ℓ)-1 by linarith)]

lemma closedDisc_zero {U:Set ℂ}{z:ℂ}(B:ClosedBasinDisc U z):B.Ψ 0=z:=
  (B.eqOpen (mem_ball_self one_pos)).trans B.ψ0

lemma closedConj_boundary_norm {U V:Set ℂ}{z w:ℂ}(B:ClosedBasinDisc U z)(D:ClosedBasinDisc V w)
    (H:ℂ≃ₜℂ)(hH:H '' U=V){u:ℂ}(hu:‖u‖=1):
    ‖closedConj B D H u‖=1:=by
  have huB:u∈closedBall (0:ℂ) 1:=mem_closedBall_zero_iff.2 hu.le
  have hG:=mem_closedBall_zero_iff.1 (closedConj_maps B D H hH huB)
  apply le_antisymm hG
  by_contra! hn
  have hnB:closedConj B D H u∈ball (0:ℂ) 1:=mem_ball_zero_iff.2 hn
  have h1:H (B.Ψ u)∈V:=by
    rw [←closedConj_equation B D H hH huB,D.eqOpen hnB]
    exact D.ψbij.mapsTo hnB
  rw [←hH] at h1
  obtain ⟨v,hv,hEq⟩:=h1
  have hU:B.Ψ u∈U:=H.injective hEq ▸ hv
  obtain ⟨a,ha,hA⟩:=B.ψbij.surjOn hU
  have hEq':B.Ψ a=B.Ψ u:=(B.eqOpen ha).trans hA
  have haU:=B.bij.injOn (ball_subset_closedBall ha) huB hEq'
  rw [haU,mem_ball_zero_iff,hu] at ha
  exact (lt_irrefl (1:ℝ)) ha

/-- A real physical motion transports actual closed chart data from the
initial physical frame, replacing its internal radius by the true
normalized radius in the moved basin. -/
def movedBasinFrame (F:BasinRayFrame)(H:ℂ≃ₜℂ)
    {V:Set ℂ}{w:ℂ}(D:ClosedBasinDisc V w)(hV:IsOpen V)
    (hHV:H '' F.U=V)(hHz:H F.z=w):BasinRayFrame where
  U:=V
  z:=w
  D:=D
  openU:=hV
  complU:=by rw [←hHV,←Set.image_compl_eq H.bijective];exact F.complU.image _
  E:=H '' F.E
  finiteE:=F.finiteE.image _
  markE:=by rw [closedDisc_zero,←hHz,←closedDisc_zero F.D];exact mem_image_of_mem _ F.markE
  onlyMark:=by
    intro b hb hb0 he
    obtain ⟨e,he,hee⟩:=he
    have hcl:H '' closure F.U=closure V:=by rw [H.image_closure,hHV]
    have hclE:H e∈H '' closure F.U:=by rw [hcl,hee];exact D.bij.mapsTo hb
    obtain ⟨x,hx,hxE⟩:=hclE
    have hx':x∈closure F.U:=hx
    have hxe:x=e:=H.injective hxE
    subst e
    obtain ⟨a,ha,hae⟩:=F.D.bij.surjOn hx'
    by_cases ha0:a=0
    · have hh:D.Ψ b=D.Ψ 0:=by
        rw [←hee,←hae,ha0,closedDisc_zero,closedDisc_zero,hHz]
      exact hb0 (D.bij.injOn hb (mem_closedBall_self one_pos.le) hh)
    · exact F.onlyMark a ha ha0 (hae.symm ▸ he)
  u:=closedConj F.D D H F.u
  u_norm:=closedConj_boundary_norm F.D D H hHV F.u_norm
  y:=H F.y
  R:=(F.R.map H.continuous).cast (closedConj_equation F.D D H hHV (mem_closedBall_zero_iff.2 F.u_norm.le)) rfl
  rayAvoid:=by intro t he;exact F.rayAvoid t (H.injective.mem_set_image.1 he)

theorem movedBasinFrame_move {F:BasinRayFrame}{H:ℂ≃ₜℂ}{V:Set ℂ}{w:ℂ}
    (D:ClosedBasinDisc V w)(hV:IsOpen V)(hHV:H '' F.U=V)(hHz:H F.z=w):
    BasinFrameMove F (movedBasinFrame F H D hV hHV hHz) H:=by
  refine ⟨hHV,?_,rfl,?_,rfl,fun t=>rfl⟩
  · simp only [movedBasinFrame,closedDisc_zero,hHz]
  · exact (closedConj_equation F.D D H hHV (mem_closedBall_zero_iff.2 F.u_norm.le)).symm

lemma BasinFrameMove.between {F G H:BasinRayFrame}{A B:ℂ≃ₜℂ}
    (hA:BasinFrameMove F G A)(hB:BasinFrameMove F H B):
    BasinFrameMove G H (A.symm.trans B):=by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [←hA.domain,←image_comp]
    convert hB.domain using 1
    ext x
    simp
  · change B (A.symm (G.D.Ψ 0))=H.D.Ψ 0
    rw [←hA.mark,A.symm_apply_apply,hB.mark]
  · rw [←hA.marks,←image_comp]
    convert hB.marks using 1
    ext x
    simp
  · change B (A.symm (G.D.Ψ G.u))=H.D.Ψ H.u
    rw [←hA.landing,A.symm_apply_apply,hB.landing]
  · change B (A.symm G.y)=H.y
    rw [←hA.ending,A.symm_apply_apply,hB.ending]
  · intro t
    change H.R t=B (A.symm (G.R t))
    rw [hA.ray,A.symm_apply_apply,hB.ray]

/-- Degree-independent polynomial cost of repeatedly resetting the
physical radial path. All frame data are tied to the same true motion,
not a collection of independently chosen relative homotopies. -/
theorem actual_basin_radial_frame_polynomial :
    ∃ C:ℝ,2≤C∧∃ E:ℕ,∀ (M:Motion)(r:ℝ),0≤r → r<1 →
      ∀ (F:BasinRayFrame) (G:ℝ→BasinRayFrame),
        G 0=F→(∀ a∈Icc (0:ℝ) r,BasinFrameMove F (G a) (M.H a))→
      ∀ℓ:ℝ,0≤ℓ→Short F.Eᶜ (ed F.E) F.path ℓ→
        Short (G r).Eᶜ (ed (G r).E) (G r).path (C*(1/(1-r))^E*(1+ℓ)):=by
  obtain ⟨K,hK,hChain⟩:=actual_basin_frame_chain
  let E:=⌈Real.log K/Real.log 2⌉₊
  have hE:Real.log K/Real.log 2≤E:=Nat.le_ceil _
  refine ⟨K,hK,E,?_⟩
  intro M r hr hr1 F G hG0 hMove ℓ hℓ hF
  obtain ⟨m,hm,hm'⟩:=radial_step_number hr hr1
  let S:ℕ→BasinRayFrame:=fun j=>G (radialGrid r j)
  have hS0:S 0=F:=by dsimp [S];rw [radialGrid_zero hr,hG0]
  have hSm:S m=G r:=by dsimp [S,radialGrid];rw [min_eq_left hm]
  have hMvs (j:ℕ):BasinFrameMove F (S j) (M.H (radialGrid r j)):=
    hMove _ ⟨radialGrid_nonneg hr j,min_le_left _ _⟩
  have hSteps (j:ℕ):∃ N:Motion,∃ s:ℂ,‖s‖≤1/2∧BasinFrameMove (S j) (S (j+1)) (N.H s):=by
    obtain ⟨N,hN⟩:=actual_radial_motion_step M (radialGrid_nonneg hr j) (radialGrid_mono j)
      (radialGrid_lt hr1 j) (radialGrid_step hr1 j)
    refine ⟨N.M,N.s,N.hs,?_⟩
    change BasinFrameMove (S j) (S (j+1)) N.map
    rw [hN]
    exact (hMvs j).between (hMvs (j+1))
  have hShort:=hChain S hSteps ℓ hℓ (hS0.symm ▸ hF) m
  rw [hSm] at hShort
  let X:=1/(1-r)
  have hX:1≤X:=by dsimp [X];exact (le_div_iff₀ (by linarith)).2 (by linarith)
  have hX0:0<X:=by linarith
  have hK0:0<K:=by linarith
  have hlogK:0≤Real.log K:=Real.log_nonneg (by linarith)
  have hlogX:0≤Real.log X:=Real.log_nonneg hX
  have hlog2:0<Real.log 2:=Real.log_pos one_lt_two
  have hNum:K^m≤K*X^E:=by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).1
    rw [Real.log_pow,Real.log_mul hK0.ne' (by positivity),Real.log_pow]
    have he:(Real.log X/Real.log 2)*Real.log K≤(E:ℝ)*Real.log X:=by
      calc _=(Real.log K/Real.log 2)*Real.log X:=by ring
        _≤_:=mul_le_mul_of_nonneg_right hE hlogX
    have hM:=mul_le_mul_of_nonneg_right hm' hlogK
    dsimp [X] at he ⊢
    linarith
  exact hShort.mono (mul_le_mul_of_nonneg_right hNum (by linarith))

end GeneralMultibrot.ActualMotionQuasisymmetry
