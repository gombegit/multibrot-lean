/-
Private general-degree Multibrot. Cutting the real upper Jordan
boundary at one chosen interior point per actual gate creates
exactly one boundary interval per adjacent old center. The finite
closed label theorem prevents two old stars in one interval;
the genuine gate cardinal upper bound forces all intervals occupied.
-/
module
public import GeneralMultibrot.ActualGateBoundaryLabels
public import GeneralMultibrot.ActualAnnularOrderedGateCuts

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualOldStarMarks
open GeneralMultibrot.ActualGlobalGateCount GeneralMultibrot.ActualGlobalGateExhaustion
open GeneralMultibrot.ActualGlobalGateCapIncidence GeneralMultibrot.ActualGateBoundaryLabels
open GeneralMultibrot.ActualAnnularOrderedGateCuts
open GeneralMultibrot.ActualOldCriticalGate GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.BoundedCoverWidth GeneralMultibrot.CanonicalIdeal
noncomputable section
namespace GeneralMultibrot.ActualAnnularGateAssignment
set_option maxHeartbeats 2300000

/-- Exact circular upper-boundary interval partition from complete
integer deck fibers. -/
theorem actual_boundary_intervals {Ω:Set ℂ} {Q:ℝ→ℂ}
    (hQ:Continuous Q) (hFr:∀s,Q s∈frontier Ω)
    (hQs:∀z∈frontier Ω,∃s:ℝ,Q s=z)
    (hf:∀s t:ℝ,Q s=Q t↔∃n:ℤ,t=s+n)
    {m:ℕ} (hm:0<m) (r:ℕ→ℝ) (hr:∀i<m,r i<r (i+1)) (hrm:r m=r 0+1) :
    let W:=fun i:Fin m=>Q '' Ioo (r i) (r (i+1))
    (∀i,IsPreconnected (W i))∧Pairwise (fun i j=>Disjoint (W i) (W j))∧
      (⋃i,W i)=frontier Ω\range (fun i:Fin m=>Q (r i)) := by
  dsimp only
  let W:=fun i:Fin m=>Q '' Ioo (r i) (r (i+1))
  have hmono:∀ i j : ℕ, i ≤ j → j ≤ m → r i ≤ r j:=by
    intro i j
    induction j with
    | zero=>
      intro h _
      have he:i=0:=by omega
      rw [he]
    | succ j ih=>
      intro hij hj
      by_cases he:i=j+1
      · rw [he]
      · exact (ih (by omega) (by omega)).trans (hr j (by omega)).le
  have hN(i:Fin m){s:ℝ}(hs:s∈Ioo (r i) (r (i+1))):s∈Ioo (r 0) (r 0+1):=
    ⟨(hmono 0 i (by omega) i.isLt.le).trans_lt hs.1,
      hs.2.trans_le (by rw [←hrm];exact hmono (i+1) m (by omega) le_rfl)⟩
  have hM(i:Fin m):r i∈Ico (r 0) (r 0+1):=
    ⟨hmono 0 i (by omega) i.isLt.le,(hr i i.isLt).trans_le (by rw [←hrm];exact hmono (i+1) m (by omega) le_rfl)⟩
  have hEq {s t:ℝ}(hs:s∈Ico (r 0) (r 0+1))(ht:t∈Ico (r 0) (r 0+1))(he:Q s=Q t):s=t:=by
    obtain ⟨n,hn⟩:=(hf s t).1 he
    have h1:(-1:ℝ)<n:=by linarith [hs.2,ht.1]
    have h2:(n:ℝ)<1:=by linarith [ht.2,hs.1]
    have h1':(-1:ℤ)<n:=by exact_mod_cast h1
    have h2':n<(1:ℤ):=by exact_mod_cast h2
    have hn0:n=0:=by omega
    simp [hn,hn0]
  have hNo(i:Fin m){s:ℝ}(hs:s∈Ioo (r i) (r (i+1)))(j:Fin m):s≠r j:=by
    intro he
    rw [he] at hs
    by_cases hij : j.val ≤ i.val
    · exact hs.1.not_ge (hmono j i hij i.isLt.le)
    · exact hs.2.not_ge (hmono (i.val+1) j (by omega) j.isLt.le)
  refine ⟨fun i=>isPreconnected_Ioo.image Q hQ.continuousOn,?_,?_⟩
  · intro i j hne
    refine disjoint_left.2 ?_
    rintro z ⟨s,hs,rfl⟩ ⟨t,ht,he⟩
    have heq:s=t:=hEq ⟨(hN i hs).1.le,(hN i hs).2⟩ ⟨(hN j ht).1.le,(hN j ht).2⟩ he.symm
    subst t
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact ht.1.not_ge (hs.2.le.trans (hmono (i+1) j (by omega) j.isLt.le))
    · exact hne (Fin.ext h)
    · exact hs.1.not_ge (ht.2.le.trans (hmono (j+1) i (by omega) i.isLt.le))
  · ext z
    constructor
    · rintro hz
      obtain ⟨i,s,hs,rfl⟩:=mem_iUnion.1 hz
      refine ⟨hFr _,?_⟩
      rintro ⟨j,he⟩
      exact hNo i hs j (hEq ⟨(hN i hs).1.le,(hN i hs).2⟩ (hM j) he.symm)
    · rintro ⟨hz,hNoz⟩
      obtain ⟨s,rfl⟩:=hQs z hz
      let n:ℤ:=⌊s-r 0⌋
      let t:=s-n
      have ht:t∈Ico (r 0) (r 0+1):=by
        dsimp [t,n]
        exact ⟨by linarith [Int.floor_le (s-r 0)],by linarith [Int.lt_floor_add_one (s-r 0)]⟩
      have hQe:Q t=Q s:=(hf t s).2 ⟨n,by dsimp [t];ring⟩
      have hCut:∀i<m,t≠r i:=by
        intro i hi he
        exact hNoz ⟨⟨i,hi⟩,by change Q (r i)=Q s;rw [←he];exact hQe⟩
      obtain ⟨i,hi⟩:=sorted_phase_interval hm r hr hrm ht hCut
      exact mem_iUnion.2 ⟨i,t,hi,hQe⟩

/-- Every true standard upper interval belongs to the unique adjacent
old center, and every adjacent old center has one such interval.
Every other old-star point in that interval has the same owner. -/
theorem actual_gate_interval_assignment {d:ℕ} (hd:2≤d) {c a:ℂ}
    (hc:c∈multibrotSet d) {H:ℝ} (hH:0<H) {X:Set ℂ} (hX:X.Finite)
    (hOld:∀x∈X,∃n,ExactPeriodicPoint d c x n∧1<‖cycleMultiplier d c x n‖)
    (hTwo:∃u v:ℝ,u∈oldAngles hd c X∧v∈oldAngles hd c X∧phaseAngle u≠phaseAngle v)
    (hJ:TauCeti.IsJordanDomain (cell d hd c X H a))
    {Q:ℝ→ℂ} (hQ:Continuous Q) (hFr:∀s,Q s∈frontier (cell d hd c X H a))
    (hQs:∀z∈frontier (cell d hd c X H a),∃s:ℝ,Q s=z)
    (hf:∀s t:ℝ,Q s=Q t↔∃n:ℤ,t=s+n)
    {m:ℕ} (hm:0<m) (r:ℕ→ℝ) (hr:∀i<m,r i<r (i+1)) (hrm:r m=r 0+1)
    (e:Fin m≃↥(gatePairs hd c X (cell d hd c X H a) H))
    (θ:↥(gatePairs hd c X (cell d hd c X H a) H)→ℝ)
    (hθ:∀g,θ g∈Ioo g.1.1 g.1.2)
    (hCap:∀i:Fin m,Q (r i)=physicalStrip hd c (H,θ (e i))) :
    let Ω:=cell d hd c X H a
    let W:=fun i:Fin m=>Q '' Ioo (r i) (r (i+1))
    ∃ b:Fin m≃↥(X∩frontier Ω),
      (∀i:Fin m,(b i:ℂ)∈W i)∧
      (∀(i:Fin m)(z:ℂ),z∈X→(W i∩star d hd c z).Nonempty→z=(b i:ℂ)) := by
  classical
  dsimp only
  let Ω:=cell d hd c X H a
  let T:=↥(X∩frontier Ω)
  let W:=fun i:Fin m=>Q '' Ioo (r i) (r (i+1))
  let M:=range (fun i:Fin m=>Q (r i))
  let M':=range (fun g:↥(gatePairs hd c X Ω H)=>physicalStrip hd c (H,θ g))
  have hMM:M=M':=by
    ext z
    constructor
    · rintro ⟨i,rfl⟩;exact ⟨e i,(hCap i).symm⟩
    · rintro ⟨g,rfl⟩
      obtain ⟨i,rfl⟩:=e.surjective g
      exact ⟨i,hCap i⟩
  have hMNo:Disjoint M (oldCuts d hd c X):=by
    refine disjoint_left.2 ?_
    rintro z ⟨i,rfl⟩ hz
    change Q (r i)∈oldCuts d hd c X at hz
    rw [hCap] at hz
    exact (e i).2.2.1.2.2.2.2 _ ((actual_old_cut_phase_iff hd hc hH).1 hz) (hθ (e i))
  obtain ⟨hWc,hWd,hWU⟩:=actual_boundary_intervals hQ hFr hQs hf hm r hr hrm
  have hWS(i:Fin m):W i⊆frontier Ω\M':=by
    rw [←hMM,←hWU]
    exact subset_iUnion _ i
  have hSelf(x:↥X):x.1∈star d hd c x.1:=by
    obtain ⟨p,hp,hμ⟩:=hOld _ x.2
    exact star_center_mem (full_phases_finite_nonempty hd hc hp hμ).2
  have hLabel(x:T):∃i:Fin m,x.1∈W i:=by
    have hn:x.1∉M:=fun he=>disjoint_left.1 hMNo he (mem_iUnion₂.2 ⟨x.1,x.2.1,hSelf ⟨x.1,x.2.1⟩⟩)
    exact mem_iUnion.1 (hWU.symm ▸ (show x.1∈frontier Ω\M from ⟨x.2.2,hn⟩))
  choose j hj using hLabel
  have hJi:Injective j:=by
    intro x y he
    apply Subtype.ext
    have hx:(W (j x)∩star d hd c x.1).Nonempty:=⟨x.1,hj x,hSelf ⟨x.1,x.2.1⟩⟩
    have hy:(W (j x)∩star d hd c y.1).Nonempty:=⟨y.1,he.symm ▸ hj y,hSelf ⟨y.1,y.2.1⟩⟩
    exact congrArg (fun z:↥X=>z.1) (actual_boundary_arc_one_old_star hd hc hH hX hOld hTwo hJ θ hθ (hWc (j x)) (hWS (j x)) ⟨x.1,x.2.1⟩ ⟨y.1,y.2.1⟩ hx hy)
  letI:Finite T:=(hX.inter_of_left _).to_subtype
  have hCard:Nat.card T=m:=by
    apply le_antisymm
    · simpa using Nat.card_le_card_of_injective j hJi
    · have hL:=actual_global_gate_count_le_adjacent hd hc hX hOld hH hJ
      rw [←Nat.card_congr e,Nat.card_fin] at hL
      exact hL
  letI:Fintype T:=Fintype.ofFinite T
  let E:T≃Fin m:=Fintype.equivOfCardEq (by rw [←Nat.card_eq_fintype_card,Fintype.card_fin];exact hCard)
  have hs:Surjective j:=by
    exact fun i=>by
      obtain ⟨x,hx⟩:=Finite.surjective_of_injective (E.symm.injective.comp hJi) (E.symm i)
      exact ⟨x,E.symm.injective hx⟩
  let b:Fin m≃T:=(Equiv.ofBijective j ⟨hJi,hs⟩).symm
  have hb(i:Fin m):j (b i)=i:=(Equiv.ofBijective j ⟨hJi,hs⟩).apply_symm_apply i
  have hbW(i:Fin m):(b i:ℂ)∈W i:=by
    have he:=hj (b i)
    rw [hb i] at he
    exact he
  refine ⟨b,hbW,?_⟩
  intro i z hz he
  have hx:(W i∩star d hd c (b i:ℂ)).Nonempty:=⟨b i,hbW i,hSelf ⟨b i,(b i).2.1⟩⟩
  exact congrArg (fun z:↥X=>z.1) (actual_boundary_arc_one_old_star hd hc hH hX hOld hTwo hJ θ hθ (hWc i) (hWS i) ⟨z,hz⟩ ⟨b i,(b i).2.1⟩ he hx)

end GeneralMultibrot.ActualAnnularGateAssignment
