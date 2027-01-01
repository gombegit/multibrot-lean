/-
Private general-degree Multibrot. Cut each true physical old gate
at one interior cap point. The residual actual Jordan frontier is
covered by finitely many closed labels, one for each old center:
its full star plus the adjacent closed cap halves. Distinct labels
can intersect only at the selected cut points. Thus a connected
boundary arc avoiding all standard cut endpoints cannot meet two
old stars. No presumed ordering of old gate labels.
-/
module
public import GeneralMultibrot.ActualGlobalGateCapIncidence
public import GeneralMultibrot.ActualExcludedClosedPieces
public import GeneralMultibrot.ActualGateEndpointDistinct
public import GeneralMultibrot.ActualOldGateCardinality

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualOldStarMarks
open GeneralMultibrot.ActualGlobalGateCount GeneralMultibrot.ActualGlobalGateExhaustion
open GeneralMultibrot.ActualGlobalGateCapIncidence GeneralMultibrot.ActualGateEndpointDistinct GeneralMultibrot.ActualOldGateCardinality
open GeneralMultibrot.ActualOldCriticalGate GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualCharacteristicGapWidth
open GeneralMultibrot.ActualExcludedClosedPieces GeneralMultibrot.CanonicalIdeal GeneralMultibrot.ActualDynamicalSectorSeparation
noncomputable section
namespace GeneralMultibrot.ActualGateBoundaryLabels
set_option maxHeartbeats 2100000

/-- Closed halfcap angles adjoining a chosen endpoint of the true
gate. The only common point of the two halves is the chosen angle. -/
def halfCapAngles {ι:Type*} (A B θ:ι→ℝ) (k:ι×Bool):Set ℝ:=
  if k.2 then Icc (θ k.1) (B k.1) else Icc (A k.1) (θ k.1)

theorem halfCap_classify {ι:Type*} {A B θ:ι→ℝ} (hθ:∀g,θ g∈Ioo (A g) (B g))
    {k:ι×Bool} {s:ℝ} (hs:s∈halfCapAngles A B θ k) :
    s=endpoint A B k ∨ s=θ k.1 ∨
      (s∈Ioo (A k.1) (B k.1) ∧ (if k.2 then θ k.1<s else s<θ k.1)) := by
  rcases k with ⟨g,b⟩
  cases b
  · simp [halfCapAngles,endpoint] at hs ⊢
    by_cases he:s=A g
    · exact Or.inl he
    by_cases hf:s=θ g
    · exact Or.inr (Or.inl hf)
    exact Or.inr (Or.inr ⟨⟨lt_of_le_of_ne hs.1 (fun h=>he h.symm),hs.2.trans_lt (hθ g).2⟩,lt_of_le_of_ne hs.2 hf⟩)
  · simp [halfCapAngles,endpoint] at hs ⊢
    by_cases he:s=B g
    · exact Or.inl he
    by_cases hf:s=θ g
    · exact Or.inr (Or.inl hf)
    exact Or.inr (Or.inr ⟨⟨(hθ g).1.trans_le hs.1,lt_of_le_of_ne hs.2 he⟩,lt_of_le_of_ne hs.1 (fun h=>hf h.symm)⟩)

/-- All closed boundary labels induced by the true chosen gate cut
points. On the complement of these points, different labels
remain disjoint, and each actual old star is assigned itself. -/
theorem actual_gate_boundary_closed_labels {d:ℕ} (hd:2≤d) {c a:ℂ}
    (hc:c∈multibrotSet d) {H:ℝ} (hH:0<H) {X:Set ℂ} (hX:X.Finite)
    (hOld:∀x∈X,∃n,ExactPeriodicPoint d c x n∧1<‖cycleMultiplier d c x n‖)
    (hTwo:∃u v:ℝ,u∈oldAngles hd c X∧v∈oldAngles hd c X∧phaseAngle u≠phaseAngle v)
    (hJordan:TauCeti.IsJordanDomain (cell d hd c X H a))
    (θ:↥(gatePairs hd c X (cell d hd c X H a) H)→ℝ)
    (hθ:∀g,θ g∈Ioo g.1.1 g.1.2) :
    let Ω:=cell d hd c X H a
    let ι:=↥(gatePairs hd c X Ω H)
    let M:=range (fun g:ι=>physicalStrip hd c (H,θ g))
    ∃D:↥X→Set ℂ,(∀x,IsClosed (D x))∧
      (∀x,star d hd c x.1⊆D x)∧
      frontier Ω⊆⋃x,D x∧(∀x y,x≠y→D x∩D y⊆M) := by
  classical
  dsimp only
  let Ω:=cell d hd c X H a
  let ι:=↥(gatePairs hd c X Ω H)
  letI:Finite ι:=gate_pairs_finite hd hc hX hOld Ω H
  letI:Finite ↥X:=hX.to_subtype
  let A:ι→ℝ:=fun g=>g.1.1
  let B:ι→ℝ:=fun g=>g.1.2
  have hEnd(k:ι×Bool):phaseAngle (endpoint A B k)∈oldPhaseUnion hd c X:=by
    rcases k with ⟨i,s⟩
    cases s
    · exact i.2.2.1.1
    · exact i.2.2.1.2.1
  have hB(k:ι×Bool):∃b∈X,endpoint A B k∈landingAngles d hd c b:=by
    obtain ⟨b,hb,hPh⟩:=mem_iUnion₂.1 (hEnd k)
    exact ⟨b,hb,hPh.2⟩
  choose b hb hLand using hB
  let C:=fun k:ι×Bool=>physicalStrip hd c '' ({H}×ˢhalfCapAngles A B θ k)
  let M:=range (fun g:ι=>physicalStrip hd c (H,θ g))
  let D:=fun x:↥X=>star d hd c x.1∪⋃k:ι×Bool,⋃(_ : b k=x.1),C k
  have hCC(k:ι×Bool):IsCompact (C k):=by
    have hIc:IsCompact (halfCapAngles A B θ k):=by
      rcases k with ⟨g,s⟩
      cases s <;> simp [halfCapAngles,isCompact_Icc]
    exact ((isCompact_singleton (x:=H)).prod hIc).image_of_continuousOn
      ((continuousOn_physicalStrip hd hc).mono fun z hz=>by have ht:z.1=H:=hz.1;change 0<z.1;rw [ht];exact hH)
  have hDC(x:↥X):IsClosed (D x):=by
    obtain ⟨p,hp,hμ⟩:=hOld _ x.2
    refine (star_isClosed hd hc (full_phases_finite_nonempty hd hc hp hμ).1).union ?_
    exact isClosed_iUnion_of_finite fun k=>isClosed_iUnion_of_finite fun (_ : b k=x.1)=>(hCC k).isClosed
  have hDF:frontier Ω⊆truncatedCuts d hd c X H:=by
    simpa only [compl_compl,Ω,cell] using TauCeti.frontier_connectedComponentIn_subset_compl
      (truncatedCuts_closed_connected hd hc hX hOld hH).1.isOpen_compl a
  have hCl:closure Ω⊆{z:ℂ|greenPotential d c z≤H}:=closure_minimal
    (fun z hz=>by
      change greenPotential d c z≤H
      exact le_of_lt (lt_of_not_ge (fun he=>connectedComponentIn_subset _ _ hz (Or.inr he))))
    (isClosed_le ((continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)) continuous_const)
  have hCStar(k:ι×Bool):physicalStrip hd c (H,endpoint A B k)∈star d hd c (b k):=
    ray_sub_star hd (hLand k) ⟨H,hH.le,by simp [completedRay,extendLanding,hH]⟩
  have hClass(k:ι×Bool){z:ℂ}(hz:z∈C k) (hzM:z∉M):
      z∈star d hd c (b k) ∨
      ∃s:ℝ,s∈Ioo (A k.1) (B k.1)∧(if k.2 then θ k.1<s else s<θ k.1)∧z=physicalStrip hd c (H,s) := by
    obtain ⟨⟨t,s⟩,⟨ht,hs⟩,he⟩:=hz
    change t=H at ht;subst t
    change s∈halfCapAngles A B θ k at hs
    rcases halfCap_classify hθ hs with h|h|h
    · subst s;exact Or.inl (he ▸ hCStar k)
    · subst s;exact (hzM ⟨k.1,he⟩).elim
    · exact Or.inr ⟨s,h.1,h.2,he.symm⟩
  have hNoInterior(k:ι){s:ℝ}(hs:s∈Ioo (A k) (B k)) {x:↥X} :
      physicalStrip hd c (H,s)∉star d hd c x.1:=by
    intro he
    exact k.2.2.1.2.2.2.2 s ((actual_old_cut_phase_iff hd hc hH).1
      (mem_iUnion₂.2 ⟨x.1,x.2,he⟩)) hs
  have hCCover:frontier Ω⊆⋃x,D x:=by
    intro z hz
    by_cases h:z∈oldCuts d hd c X
    · obtain ⟨x,hx,hzX⟩:=mem_iUnion₂.1 h
      exact mem_iUnion.2 ⟨⟨x,hx⟩,Or.inl hzX⟩
    have hOut:z∈outer d c H:=(hDF hz).resolve_left h
    have hG:greenPotential d c z=H:=le_antisymm (hCl (frontier_subset_closure hz)) hOut
    have he:=actual_open_outer_frontier_eq_gates hd hc hX hOld hTwo hH (a:=a)
    obtain ⟨g,⟨⟨t,s⟩,⟨ht,hS⟩,rfl⟩⟩:=mem_iUnion.1 (he ▸ (show z∈{z|z∈frontier Ω∧greenPotential d c z=H∧z∉oldCuts d hd c X} from ⟨hz,hG,h⟩))
    change t=H at ht;subst t
    by_cases hs:s≤θ g
    · exact mem_iUnion.2 ⟨⟨b (g,false),hb (g,false)⟩,Or.inr
        (mem_iUnion₂.2 ⟨(g,false),rfl,⟨(H,s),⟨rfl,by simpa [halfCapAngles] using And.intro hS.1.le hs⟩,rfl⟩⟩)⟩
    · exact mem_iUnion.2 ⟨⟨b (g,true),hb (g,true)⟩,Or.inr
        (mem_iUnion₂.2 ⟨(g,true),rfl,⟨(H,s),⟨rfl,by simpa [halfCapAngles] using And.intro (le_of_not_ge hs) hS.2.le⟩,rfl⟩⟩)⟩
  have hDis:∀x y:↥X,x≠y→D x∩D y⊆M:=by
    intro x y hxy z hz
    by_contra hn
    have classify(x:↥X)(hz:z∈D x):
        z∈star d hd c x.1∨
        ∃ k:ι×Bool,b k=x.1∧∃s:ℝ,s∈Ioo (A k.1) (B k.1)∧
          (if k.2 then θ k.1<s else s<θ k.1)∧z=physicalStrip hd c (H,s):=by
      rcases hz with h|h
      · exact Or.inl h
      obtain ⟨k,hk,hC⟩:=mem_iUnion₂.1 h
      rcases hClass k hC hn with h|h
      · exact Or.inl (hk ▸ h)
      · exact Or.inr ⟨k,hk,h⟩
    rcases classify x hz.1 with hx|⟨k,hkx,s,hs,hside,hzs⟩ <;>
      rcases classify y hz.2 with hy|⟨l,hly,t,ht,htside,hzt⟩
    · exact disjoint_left.1 (star_disjoint hd hc (fun he=>hxy (Subtype.ext he))) hx hy
    · rw [hzt] at hx
      exact hNoInterior l.1 ht hx
    · rw [hzs] at hy
      exact hNoInterior k.1 hs hy
    · have heq:physicalStrip hd c (H,s)=physicalStrip hd c (H,t):=hzs.symm.trans hzt
      obtain ⟨_,j,hj⟩:=(physicalStrip_fibers hd hc hH hH).1 heq
      have hPhase:phaseAngle s=phaseAngle t:=(phaseAngle_eq_iff.2 ⟨j,hj⟩).symm
      have hkl:k.1=l.1:=by
        by_contra h
        exact disjoint_left.1 (gate_open_phase_disjoint hd c X Ω H h) ⟨s,hs,rfl⟩ ⟨t,ht,hPhase.symm⟩
      have hst:s=t:=by
        have ht':t∈Ioo (A k.1) (B k.1):=hkl.symm ▸ ht
        have hWidth:B k.1<A k.1+1:=k.1.2.2.2.1
        rcases lt_trichotomy s t with h|h|h
        · exact (phaseAngle_ne_of_strict_turn h (ht'.2.trans (hWidth.trans (by linarith [hs.1]))) hPhase).elim
        · exact h
        · exact (phaseAngle_ne_of_strict_turn h (hs.2.trans (hWidth.trans (by linarith [ht'.1]))) hPhase.symm).elim
      have hBool:k.2=l.2:=by
        by_contra h
        rw [←hst,←hkl] at htside
        rcases k with ⟨g,e⟩
        rcases l with ⟨j,f⟩
        cases e <;> cases f <;> simp_all <;> linarith
      exact hxy (Subtype.ext (hkx.symm.trans ((congrArg b (Prod.ext hkl hBool)).trans hly)))
  exact ⟨D,hDC,fun x=>subset_union_left,hCCover,hDis⟩

/-- Connected pieces of the actual frontier that avoid standard cut
endpoints meet at most one old star. Relatively closed labels make
the argument valid even for wildly shaped inner continua. -/
theorem actual_boundary_arc_one_old_star {d:ℕ} (hd:2≤d) {c a:ℂ}
    (hc:c∈multibrotSet d) {H:ℝ} (hH:0<H) {X:Set ℂ} (hX:X.Finite)
    (hOld:∀x∈X,∃n,ExactPeriodicPoint d c x n∧1<‖cycleMultiplier d c x n‖)
    (hTwo:∃u v:ℝ,u∈oldAngles hd c X∧v∈oldAngles hd c X∧phaseAngle u≠phaseAngle v)
    (hJordan:TauCeti.IsJordanDomain (cell d hd c X H a))
    (θ:↥(gatePairs hd c X (cell d hd c X H a) H)→ℝ)
    (hθ:∀g,θ g∈Ioo g.1.1 g.1.2)
    {W:Set ℂ} (hW:IsPreconnected W) (hWsub:W⊆frontier (cell d hd c X H a)\range (fun g=>physicalStrip hd c (H,θ g))) :
    ∀x y:↥X,(W∩star d hd c x.1).Nonempty→(W∩star d hd c y.1).Nonempty→x=y := by
  classical
  obtain ⟨D,hDC,hDS,hCov,hInter⟩:=actual_gate_boundary_closed_labels hd hc hH hX hOld hTwo hJordan θ hθ
  intro x y hx hy
  by_contra hxy
  let T:=frontier (cell d hd c X H a)\range (fun g=>physicalStrip hd c (H,θ g))
  let E:=fun x:↥X=>(Subtype.val : T→ℂ) ⁻¹' D x
  let V: Set T := Subtype.val ⁻¹' W
  letI:Finite ↥X:=hX.to_subtype
  have hVc:IsPreconnected V:=by
    have he:(Subtype.val : T→ℂ) '' V=W:=by
      ext z
      constructor
      · rintro ⟨w,hw,rfl⟩;exact hw
      · intro h;exact ⟨⟨z,hWsub h⟩,h,rfl⟩
    exact IsInducing.subtypeVal.isPreconnected_image.mp (he.symm ▸ hW)
  have hED:Pairwise (fun x y=>Disjoint (E x) (E y)):=by
    intro x y h
    exact disjoint_left.2 (fun z hz hw=>z.2.2 (hInter x y h ⟨hz,hw⟩))
  obtain ⟨u,huW,huStar⟩:=hx
  obtain ⟨v,hvW,hvStar⟩:=hy
  have hVne:V.Nonempty:=⟨⟨u,hWsub huW⟩,huW⟩
  have hVC:V⊆⋃x,E x:=by
    intro z hz
    obtain ⟨k,hk⟩:=mem_iUnion.1 (hCov z.2.1)
    exact mem_iUnion.2 ⟨k,hk⟩
  obtain ⟨k,hk⟩:=finite_disjoint_closed_cover_one (fun z=>(hDC z).preimage continuous_subtype_val) hED hVc hVne hVC
  have hxk:x=k:=by
    by_contra h;exact disjoint_left.1 (hED h) (show ⟨u,hWsub huW⟩∈E x from hDS x huStar) (hk (show ⟨u,hWsub huW⟩∈V from huW))
  have hyk:y=k:=by
    by_contra h;exact disjoint_left.1 (hED h) (show ⟨v,hWsub hvW⟩∈E y from hDS y hvStar) (hk (show ⟨v,hWsub hvW⟩∈V from hvW))
  exact hxy (hxk.trans hyk.symm)

theorem actual_global_gate_count_le_adjacent {d:ℕ} (hd:2≤d) {c a:ℂ}
    (hc:c∈multibrotSet d) {X:Set ℂ} (hX:X.Finite)
    (hOld:∀x∈X,∃p,ExactPeriodicPoint d c x p∧1<‖cycleMultiplier d c x p‖)
    {H:ℝ} (hH:0<H) (hJordan:TauCeti.IsJordanDomain (cell d hd c X H a))
    :
    Nat.card ↥(gatePairs hd c X (cell d hd c X H a) H)≤Nat.card ↥(X∩frontier (cell d hd c X H a)) := by
  let Ω:=cell d hd c X H a
  let ι:=↥(gatePairs hd c X Ω H)
  letI:Finite ι:=gate_pairs_finite hd hc hX hOld Ω H
  let A:ι→ℝ:=fun g=>g.1.1
  let B:ι→ℝ:=fun g=>g.1.2
  have hEnd(k:ι×Bool):phaseAngle (endpoint A B k)∈oldPhaseUnion hd c X:=by
    rcases k with ⟨i,s⟩
    cases s
    · exact i.2.2.1.1
    · exact i.2.2.1.2.1
  have hB(k:ι×Bool):∃b∈X,endpoint A B k∈landingAngles d hd c b:=by
    obtain ⟨b,hb,hPh⟩:=mem_iUnion₂.1 (hEnd k)
    exact ⟨b,hb,hPh.2⟩
  choose b hb hLand using hB
  have hNo(k:ι×Bool):Disjoint (actualClosedRay hd c (endpoint A B k) (b k)) Ω:=by
    refine disjoint_left.2 ?_
    intro z hz hzΩ
    have hzStar:z∈oldCuts d hd c X:=mem_iUnion₂.2 ⟨b k,hb k,ray_sub_star hd (hLand k) hz⟩
    exact connectedComponentIn_subset _ _ hzΩ (Or.inl hzStar)
  exact actual_gate_card_le_adjacent_vertices hd hc hJordan hX hH
    (fun g=>g.2.2.1.2.2.1) (fun g=>g.2.2.2.2) hb hLand hNo
    (actual_distinct_gate_endpoint_phases hd hc hJordan hH (fun g=>g.2.2.1.2.2.1)
      (fun g=>g.2.2.2.1) (gate_open_phase_disjoint hd c X Ω H)
      (fun g=>g.2.2.2.2) hLand hNo)

end GeneralMultibrot.ActualGateBoundaryLabels
