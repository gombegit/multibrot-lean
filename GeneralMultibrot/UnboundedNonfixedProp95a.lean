/- Actual all-phase Proposition 9.5(a) for every satellite-center
Frame, conditional solely on the independent simultaneous
shortening estimate (Lemma 9.4) and current path-length bound. -/
module
public import GeneralMultibrot.UnboundedActualFrameUndo
public import GeneralMultibrot.UnboundedActualProp95a
public import GeneralMultibrot.UnboundedNonfixedFrameUndo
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
open GeneralMultibrot.UnboundedActualProp95a GeneralMultibrot.UnboundedNonfixedPairs GeneralMultibrot.UnboundedNonfixedFrameUndo
namespace GeneralMultibrot.UnboundedNonfixedProp95a
set_option maxHeartbeats 2800000
variable [Deg:CuspDegree] {C:ℝ}

theorem actual_nonfixed_prop95a (hC:1≤C):
    ∃B:ℝ,0<B∧∀(F:Frame C) (c:ℂ) (hc:IsCenter Deg.d c F.n)
      (G:MarkedPhaseFamily Deg.d F.n c) (T:ℤ→CuspTuple)
      (hS:(F.S:Set ℂ)=centerMarks Deg.d c)
      (hT:∀i,GoodCusp Deg.d F.n c G (idx F.n i) (F.P i) (T i)),
      (∀i,(T i).η=F.η i∧(T i).y=F.y i∧(T i).τ=F.τ i)→
      ∀(K R x₁ x₂:ℝ) (τ:ℕ),0≤x₁→
      (∀i α θ L s,α∈Ioo (-(1/2):ℝ) (1/2)→
        Pair Deg.d F.n Deg.hd c G (idx F.n i) α θ→NF Deg.d α→
        End Deg.d Deg.hd c (F.P i) (T i).A α θ L→
        (F.n:ℝ)*x₁≤s→s≤(F.n:ℝ)*x₂→
        PairLen Deg.d F.n c G (F.P i) (T i).A α L s K)→
      Shortening F G T τ K R→
      ∀(i:ℤ) {α θ:ℝ} {L:ℝ→ℂ} {s:ℝ},α∈Ioo (-(1/2):ℝ) (1/2)→
        Pair Deg.d F.n Deg.hd c G (idx F.n i) α θ→NF Deg.d α→
        End Deg.d Deg.hd c (F.P i) (T i).A α θ L→
        (F.n:ℝ)*(x₁+τ+1)≤s→s≤(F.n:ℝ)*x₂→
        dd 0 (L s)≤R+B*Real.log (2*F.k)∧(idx F.n i=1→dd 0 (L s)≤R):=by
  obtain ⟨B,hB,hU⟩:=actual_nonfixed_frame_undo (Deg:=Deg) hC
  refine ⟨B,hB,?_⟩
  intro F c hc G T hS hT hTau K R x₁ x₂ τ hx₁ hlen h94 i α θ L s hα hP hNF hL hs₁ hs₂
  have hchoose:∀j:ℕ,∃m:ℕ,m<F.n∧(j<F.n→idx F.n (i+m)=idx F.n (j:ℤ)):=by
    intro j
    by_cases hj:j<F.n
    · obtain ⟨m,hm,he⟩:=exists_phase_shift F G T hS hT i j hj
      exact ⟨m,hm,fun _=>he.trans (idx_nat F G T hS hT hj).symm⟩
    · exact ⟨0,F.n_pos,fun h=>False.elim (hj h)⟩
  choose m hm heq using hchoose
  have hImg:∀j:ℕ,∃β∈Ioo (-(1/2):ℝ) (1/2),∃L':ℝ→ℂ,
     Pair Deg.d F.n Deg.hd c G (idx F.n (i+m j)) β ((Deg.d:ℝ)^(m j)*θ)∧NF Deg.d β∧
     End Deg.d Deg.hd c (F.P (i+m j)) (T (i+m j)).A β ((Deg.d:ℝ)^(m j)*θ) L'∧
     ∀t:ℝ,dd 0 (L (t+m j))≤dd 0 (L' t)+B*Real.log (2*F.k)∧
       (idx F.n i=1→dd 0 (L (t+m j))≤dd 0 (L' t)):=fun j=>
    hU F c hc G T hS hT hTau i (m j) (hm j) hα hP hNF hL
  choose β hβ L' hP' hNF' hL' hUndo using hImg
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
    exact ⟨ψ,hψ,r,V,hr,hPψ,hV,hlen _ _ _ _ _ hψ hPψ (nf_of_full_image hPj.periodic (hNF' j) hr) hV (hDepth j).1 (hDepth j).2⟩)
  have hu:=hUndo j (s-m j)
  rw [sub_add_cancel] at hu
  exact ⟨by linarith [hu.1,hR],fun hi=>(hu.2 hi).trans hR⟩


end GeneralMultibrot.UnboundedNonfixedProp95a
