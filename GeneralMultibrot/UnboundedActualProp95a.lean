/- Actual all-phase Proposition 9.5(a) for every satellite-center
Frame, conditional solely on the independent simultaneous
shortening estimate (Lemma 9.4) and current path-length bound. -/
module
public import GeneralMultibrot.UnboundedActualFrameUndo
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.UnboundedActualRayPairEnd
open GeneralMultibrot.UnboundedActualCenterNetLift GeneralMultibrot.UnboundedActualCenterWind
open GeneralMultibrot.UnboundedActualCenterFrame GeneralMultibrot.UnboundedActualCenterCuspFamily
open GeneralMultibrot.UnboundedCenterIntegerIndex GeneralMultibrot.CenterPhaseDynamics
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedActualArmHalfplane GeneralMultibrot.UnboundedActualPairPath
open GeneralMultibrot.UnboundedActualFrameUndo
namespace GeneralMultibrot.UnboundedActualProp95a
set_option maxHeartbeats 2800000
variable [Deg:CuspDegree]
variable {C:ℝ} (F:Frame C) {c:ℂ} (G:MarkedPhaseFamily Deg.d F.n c) (T:ℤ→CuspTuple)
variable (hS:(F.S:Set ℂ)=centerMarks Deg.d c)
variable (hT:∀i,GoodCusp Deg.d F.n c G (idx F.n i) (F.P i) (T i))

/-- Exact simultaneous shortening output needed from Lemma 9.4. -/
def Shortening (τ:ℕ) (K R:ℝ):Prop:=
  ∀ (α θ s:ℕ→ℝ) (L:ℕ→ℝ→ℂ),
  (∀j<F.n,α j∈Ioo (-(1/2):ℝ) (1/2)∧
    Pair Deg.d F.n Deg.hd c G (idx F.n (j:ℤ)) (α j) (θ j)∧
    End Deg.d Deg.hd c (F.P j) (T j).A (α j) (θ j) (L j)∧
    ((τ*F.n:ℕ):ℝ)≤s j∧
    ∃β∈Ioo (-(1/2):ℝ) (1/2),∃r:ℤ,∃L':ℝ→ℂ,
      (Deg.d:ℝ)^τ*α j=β+r∧
      Pair Deg.d F.n Deg.hd c G (idx F.n (j:ℤ)) β ((Deg.d:ℝ)^(τ*F.n)*θ j)∧
      End Deg.d Deg.hd c (F.P j) (T j).A β ((Deg.d:ℝ)^(τ*F.n)*θ j) L'∧
      PairLen Deg.d F.n c G (F.P j) (T j).A β L' (s j-(τ*F.n:ℕ)) K) →
  ∃j<F.n,dd 0 (L j (s j))≤R

include hS hT in
lemma end_congr {i j:ℤ} (he:idx F.n i=idx F.n j) {α θ:ℝ} {L:ℝ→ℂ}
    (h:End Deg.d Deg.hd c (F.P i) (T i).A α θ L):
    End Deg.d Deg.hd c (F.P j) (T j).A α θ L:=by
  refine ⟨h.cont,?_,?_⟩
  · rw [←frame_arm_congr F G T hS hT he (angleLog_H α)]
    exact h.lim
  · intro s
    rw [←F_cover_congr F G T hS hT he]
    exact h.lift _

/-- If all-phase length is bounded on the depth interval and one
simultaneous shortening is available, every genuine ray end has a
uniform logarithmic bound. The critical-value phase loses nothing.
All constants precede the choice of period/denominator/center. -/
theorem actual_prop95a (hC:1≤C):
    ∃B:ℝ,0<B∧∀(F:Frame C) (c:ℂ) (hc:IsCenter Deg.d c F.n)
      (G:MarkedPhaseFamily Deg.d F.n c) (T:ℤ→CuspTuple)
      (hS:(F.S:Set ℂ)=centerMarks Deg.d c)
      (hT:∀i,GoodCusp Deg.d F.n c G (idx F.n i) (F.P i) (T i)),
      (∀i,(T i).η=F.η i∧(T i).y=F.y i∧(T i).τ=F.τ i)→
      ∀(K R x₁ x₂:ℝ) (τ:ℕ),0≤x₁→
      (∀i α θ L s,α∈Ioo (-(1/2):ℝ) (1/2)→
        Pair Deg.d F.n Deg.hd c G (idx F.n i) α θ→
        End Deg.d Deg.hd c (F.P i) (T i).A α θ L→
        (F.n:ℝ)*x₁≤s→s≤(F.n:ℝ)*x₂→
        PairLen Deg.d F.n c G (F.P i) (T i).A α L s K)→
      Shortening F G T τ K R→
      ∀(i:ℤ) {α θ:ℝ} {L:ℝ→ℂ} {s:ℝ},α∈Ioo (-(1/2):ℝ) (1/2)→
        Pair Deg.d F.n Deg.hd c G (idx F.n i) α θ→
        End Deg.d Deg.hd c (F.P i) (T i).A α θ L→
        (F.n:ℝ)*(x₁+τ+1)≤s→s≤(F.n:ℝ)*x₂→
        dd 0 (L s)≤R+B*Real.log (2*F.k)∧(idx F.n i=1→dd 0 (L s)≤R):=by
  obtain ⟨B,hB,hU⟩:=actual_frame_undo (Deg:=Deg) hC
  refine ⟨B,hB,?_⟩
  intro F c hc G T hS hT hTau K R x₁ x₂ τ hx₁ hlen h94 i α θ L s hα hP hL hs₁ hs₂
  have hchoose:∀j:ℕ,∃m:ℕ,m<F.n∧(j<F.n→idx F.n (i+m)=idx F.n (j:ℤ)):=by
    intro j
    by_cases hj:j<F.n
    · obtain ⟨m,hm,he⟩:=exists_phase_shift F G T hS hT i j hj
      exact ⟨m,hm,fun _=>he.trans (idx_nat F G T hS hT hj).symm⟩
    · exact ⟨0,F.n_pos,fun h=>False.elim (hj h)⟩
  choose m hm heq using hchoose
  have hImg:∀j:ℕ,∃β∈Ioo (-(1/2):ℝ) (1/2),∃L':ℝ→ℂ,
     Pair Deg.d F.n Deg.hd c G (idx F.n (i+m j)) β ((Deg.d:ℝ)^(m j)*θ)∧
     End Deg.d Deg.hd c (F.P (i+m j)) (T (i+m j)).A β ((Deg.d:ℝ)^(m j)*θ) L'∧
     ∀t:ℝ,dd 0 (L (t+m j))≤dd 0 (L' t)+B*Real.log (2*F.k)∧
       (idx F.n i=1→dd 0 (L (t+m j))≤dd 0 (L' t)):=fun j=>
    hU F c hc G T hS hT hTau i (m j) (hm j) hα hP hL
  choose β hβ L' hP' hL' hUndo using hImg
  have hM:∀j,(m j:ℝ)≤F.n:=fun j=>by exact_mod_cast (hm j).le
  have hN:0<(F.n:ℝ):=by exact_mod_cast F.n_pos
  have hτ:((τ*F.n:ℕ):ℝ)=(F.n:ℝ)*τ:=by push_cast;ring
  have hDepth:∀j,(F.n:ℝ)*x₁≤s-(m j:ℝ)-(τ*F.n:ℕ)∧s-(m j:ℝ)-(τ*F.n:ℕ)≤(F.n:ℝ)*x₂:=by
    intro j
    constructor
    · rw [hτ]
      nlinarith [hM j]
    · rw [hτ]
      linarith [Nat.cast_nonneg (α:=ℝ) (m j),mul_nonneg hN.le (Nat.cast_nonneg τ)]
  obtain ⟨j,hj,hR⟩:=h94 β (fun j=>(Deg.d:ℝ)^(m j)*θ) (fun j=>s-m j) L' (by
    intro j hj
    have hPj:Pair Deg.d F.n Deg.hd c G (idx F.n (j:ℤ)) (β j) ((Deg.d:ℝ)^(m j)*θ):=(heq j hj) ▸ hP' j
    have hEj:=end_congr F G T hS hT (heq j hj) (hL' j)
    refine ⟨hβ j,hPj,hEj,?_,?_⟩
    · have hh:0≤(F.n:ℝ)*x₁:=by positivity
      linarith [(hDepth j).1]
    obtain ⟨ψ,hψ,r,hr,hPψ⟩:=actual_pair_image_full_centered Deg.hd hc G (idx_lt F.n_pos _) hPj (hβ j) τ
    obtain ⟨V,hV⟩:=actual_pair_end Deg.hd hc G (frame_cover F G T hS hT j) (hT j).A_maps (hT j).A_eq hPψ.lands
    exact ⟨ψ,hψ,r,V,hr,hPψ,hV,hlen _ _ _ _ _ hψ hPψ hV (hDepth j).1 (hDepth j).2⟩)
  have hu:=hUndo j (s-m j)
  rw [sub_add_cancel] at hu
  exact ⟨by linarith [hu.1,hR],fun hi=>(hu.2 hi).trans hR⟩

end GeneralMultibrot.UnboundedActualProp95a
