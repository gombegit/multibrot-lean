/-
Private general-degree Multibrot.
Exact boundary-to-interior fiber matching on a true physical preimage
component over a regular approachable boundary value. No global Jordan
extension of the component or selected branch count is assumed.
-/
module
public import GeneralMultibrot.ActualMarkedRaySheet
public import GeneralMultibrot.ActualValuePhaseRawCore
public import GeneralMultibrot.ActualSectorJordanApproach
public import GeneralMultibrot.TauCeti.Topology.FiberBundle.Trivialization

@[expose] public section
open Set Filter Topology Metric Complex Function Bundle
open GeneralMultibrot GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualMarkedPreimageIsolation
open GeneralMultibrot.ActualReturnDegree GeneralMultibrot.ActualMarkedRaySheet
open GeneralMultibrot.ActualLittleConnected GeneralMultibrot.ActualValuePhaseRawCore
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualSectorJordanApproach
open GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.DynamicalRays
open Classical
noncomputable section
namespace GeneralMultibrot.ActualBoundaryFiberCount
set_option maxHeartbeats 2000000

/-- Exact near-boundary matching, for every actual finite iterate and
every physical source component. The local regular covering over the
marked value and a preconnected target trace suffice. -/
theorem boundary_fiber_local_equiv {d:ℕ} (hd:2≤d) (c:ℂ) (n:ℕ)
    {V:Set ℂ} (hVo:IsOpen V) {q a:ℂ} (hq:q∈closure V)
    (hReg:q∉criticalValueSet d c n)
    (hTrace:TauCeti.IsPreconnectedApproachAt V q) :
    let F := (criticalIter d c)^[n]
    let W := connectedComponentIn (F ⁻¹' V) a
    ∃ N∈𝓝 q,∀ y∈V∩N,
      Nonempty ({x:ℂ // x∈closure W ∧ F x=q} ≃ {z:ℂ // z∈W ∧ F z=y}) := by
  dsimp only
  let F := (criticalIter d c)^[n]
  let W := connectedComponentIn (F ⁻¹' V) a
  let I := F ⁻¹' ({q}:Set ℂ)
  have hF : Continuous F := return_continuous d c n
  have hWC:W⊆F ⁻¹' V := connectedComponentIn_subset _ _
  let C := closure W
  have hCov : IsEvenlyCovered F q I := iterate_isCoveringMapOn hd c n q hReg
  haveI : DiscreteTopology I := hCov.1
  have hSurj : Surjective F := (criticalIter_surjective d (by omega) c).iterate n
  haveI : Nonempty I := by obtain ⟨x,hx⟩ := hSurj q;exact ⟨⟨x,hx⟩⟩
  let T := hCov.toTrivialization
  have hqT : q∈T.baseSet := hCov.mem_toTrivialization_baseSet
  obtain ⟨N,hN,hNT,hNcon⟩ := TauCeti.isPreconnectedApproachAt_def.mp hTrace _
    (T.open_baseSet.mem_nhds hqT)
  have hqN : q∈N := mem_of_mem_nhds hN
  have hNcl : q∈closure (V∩N) := by
    rw [mem_closure_iff_nhds]
    intro O hO
    obtain ⟨x,hx,hx'⟩ := mem_closure_iff_nhds.mp hq (O∩N) (inter_mem hO hN)
    exact ⟨x,hx.1,⟨hx',hx.2⟩⟩
  let g (i:I) (z:ℂ) : ℂ := T.toOpenPartialHomeomorph.symm (z,i)
  have hgi (i:I) {z:ℂ} (hz:z∈T.baseSet) : F (g i z)=z := T.proj_symm_apply' hz
  have hcoord (i:I) {z:ℂ} (hz:z∈T.baseSet) : T (g i z)=(z,i) := T.apply_symm_apply' hz
  have hleft {x:ℂ} (hx:F x∈T.baseSet) : g (T x).2 (F x)=x :=
    T.symm_apply_mk_proj (T.mem_source.mpr hx)
  have hgcont (i:I) : ContinuousOn (g i) T.baseSet :=
    T.toOpenPartialHomeomorph.continuousOn_symm.comp
      (continuous_id.prodMk continuous_const).continuousOn (fun z hz=>T.mem_target.mpr hz)
  have hBranchCon (i:I) : IsPreconnected (g i '' (V∩N)) := hNcon.image _
    ((hgcont i).mono (inter_subset_right.trans hNT))
  have hBranchMap (i:I) : g i '' (V∩N)⊆F⁻¹' V := by
    rintro _ ⟨z,hz,rfl⟩
    change F (g i z)∈V
    rw [hgi i (hNT hz.2)];exact hz.1
  have hBranchCl (i:I) : g i q∈closure (g i '' (V∩N)) := by
    have hC:ContinuousWithinAt (g i) (V∩N) q :=
      ((hgcont i).continuousAt (T.open_baseSet.mem_nhds hqT)).continuousWithinAt
    exact hC.mem_closure_image hNcl
  have hSheetOpen (i:I) : IsOpen ({x:ℂ | F x∈T.baseSet ∧ (T x).2=i}) :=
    T.isOpen_sheet T.open_baseSet subset_rfl i
  have hBranchToW (i:I) {x:ℂ} (hxW:x∈W) (hx:x∈g i '' (V∩N)) :
      g i '' (V∩N)⊆W := by
    have h:= (hBranchCon i).subset_connectedComponentIn hx (hBranchMap i)
    rwa [←connectedComponentIn_eq hxW] at h
  have hMembership (i:I) {y:ℂ} (hy:y∈V∩N) : g i y∈W ↔ g i q∈C := by
    constructor
    · intro h
      exact closure_mono (hBranchToW i h (mem_image_of_mem _ hy)) (hBranchCl i)
    · intro hi
      let E: Set ℂ := {x:ℂ|F x∈T.baseSet ∧ (T x).2=i}
      have hiE : g i q∈E := by
        change F (g i q)∈T.baseSet ∧ (T (g i q)).2=i
        rw [hgi i hqT,hcoord i hqT]
        exact ⟨hqT,rfl⟩
      have hiF : F (g i q)=q := hgi i hqT
      have hUp : E∩F⁻¹' N∈𝓝 (g i q) :=
        inter_mem ((hSheetOpen i).mem_nhds hiE) (hF.continuousAt.preimage_mem_nhds (hiF.symm ▸ hN))
      obtain ⟨x,hx,hxW⟩ := mem_closure_iff_nhds.mp hi _ hUp
      have hxV:F x∈V := hWC hxW
      have hxBranch:x∈g i '' (V∩N) := by
        refine ⟨F x,⟨hxV,hx.2⟩,?_⟩
        have e := hleft (x:=x) hx.1.1
        rw [show (T x).2=i from hx.1.2] at e
        exact e
      exact hBranchToW i hxW hxBranch (mem_image_of_mem _ hy)
  refine ⟨N,hN,?_⟩
  intro y hy
  let E1 := {x:ℂ // x∈C ∧ F x=q}
  let E2 := {z:ℂ // z∈W ∧ F z=y}
  let toFun : E1→E2 := fun x=>by
    let i := (T x.1).2
    have hxT:F x.1∈T.baseSet := Eq.mpr (congrArg (fun w:ℂ=>w∈T.baseSet) x.2.2) hqT
    have e:g i q=x.1 := (congrArg (g i) x.2.2.symm).trans (hleft hxT)
    exact ⟨g i y,(hMembership i hy).2 (e.symm ▸ x.2.1),hgi i (hNT hy.2)⟩
  let invFun : E2→E1 := fun z=>by
    let i := (T z.1).2
    have hzT:F z.1∈T.baseSet := Eq.mpr (congrArg (fun w:ℂ=>w∈T.baseSet) z.2.2) (hNT hy.2)
    have e:g i y=z.1 := (congrArg (g i) z.2.2.symm).trans (hleft hzT)
    exact ⟨g i q,(hMembership i hy).1 (e.symm ▸ z.2.1),hgi i hqT⟩
  refine ⟨⟨toFun,invFun,?_,?_⟩⟩
  · intro x
    apply Subtype.ext
    change g (T (g (T x.1).2 y)).2 q=x.1
    rw [hcoord _ (hNT hy.2)]
    have hxT:F x.1∈T.baseSet := Eq.mpr (congrArg (fun w:ℂ=>w∈T.baseSet) x.2.2) hqT
    exact (congrArg (g (T x.1).2) x.2.2.symm).trans (hleft (x:=x.1) hxT)
  · intro z
    apply Subtype.ext
    change g (T (g (T z.1).2 q)).2 y=z.1
    rw [hcoord _ hqT]
    have hzT:F z.1∈T.baseSet := Eq.mpr (congrArg (fun w:ℂ=>w∈T.baseSet) z.2.2) (hNT hy.2)
    exact (congrArg (g (T z.1).2) z.2.2.symm).trans (hleft (x:=z.1) hzT)

/-- Interior degree d transfers to all selected regular marked boundary
roots of an actual critical source component, including raw pieces before
the collars have been thickened. -/
theorem critical_boundary_fiber_natCard {d n:ℕ} (hd:2≤d) (c:ℂ) (hn:0<n)
    {V:Set ℂ} (hVo:IsOpen V) (hVc:IsPreconnected V)
    (hVb:Bornology.IsBounded V) (hVf:IsPreconnected Vᶜ)
    (h0:(criticalIter d c)^[n] 0∈V)
    (hSkip:∀ z∈connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' V) 0,
      ∀ i, 0 < i → i < n → (criticalIter d c)^[i] z≠0)
    {q:ℂ} (hq:q∈closure V) (hReg:q∉criticalValueSet d c n)
    (hTrace:TauCeti.IsPreconnectedApproachAt V q) :
    Nat.card {z:ℂ // z∈closure (connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' V) 0) ∧
      (criticalIter d c)^[n] z=q}=d := by
  let F:ℂ→ℂ := (criticalIter d c)^[n]
  have hqneq:q≠F 0 := not_mem_criticalValueSet_iff.mp hReg n hn le_rfl
  obtain ⟨N,hN,hE⟩ := boundary_fiber_local_equiv hd c n hVo hq hReg hTrace (a:=0)
  have hN' : N∩({F 0}:Set ℂ)ᶜ∈𝓝 q :=
    inter_mem hN (isClosed_singleton.isOpen_compl.mem_nhds hqneq)
  obtain ⟨y,hy,hyV⟩ := mem_closure_iff_nhds.mp hq _ hN'
  obtain ⟨e⟩ := hE y ⟨hyV,hy.1⟩
  exact (Nat.card_congr e).trans (critical_return_fiber_natCard hd c hn hVo hVc hVb hVf h0 hSkip hyV hy.2)

/-- Actual degree d of a critical-VALUE source and each intermediate
residue prior to the last critical step. Earlier phases avoid zero;
the final phase is the entire polynomial preimage of the full target
because the target contains c. -/
theorem value_phase_fiber_natCard {d n:ℕ} (hd:2≤d) (c:ℂ) (hn:0<n)
    {V:Set ℂ} (hVo:IsOpen V) (hVc:IsPreconnected V)
    (hVb:Bornology.IsBounded V) (hVf:IsPreconnected Vᶜ) (hcV:c∈V)
    {a:ℂ} (ha:(criticalIter d c)^[n] a∈V)
    (hAvoid:∀ z∈connectedComponentIn (((criticalIter d c)^[n])⁻¹' V) a,
      ∀ i<n-1,(criticalIter d c)^[i] z≠0)
    {y:ℂ} (hy:y∈V) (hyn:y≠c) :
    Nat.card {z:ℂ // z∈connectedComponentIn (((criticalIter d c)^[n])⁻¹' V) a ∧
      (criticalIter d c)^[n] z=y}=d := by
  let f := criticalIter d c
  let F := f^[n]
  let G := f^[n-1]
  let U := connectedComponentIn (F⁻¹' V) a
  have hFG (z:ℂ):f (G z)=F z := by
    dsimp [F,G]
    rw [←iterate_succ_apply' f (n-1) z,show (n-1).succ=n by omega]
  have hGi:InjOn G U := value_phase_tail_injective hd c hn hVo hVb hVf ha hAvoid
  have hGImg:G '' U=f⁻¹' V := by
    have e:=phase_image_component (i:=n-1) hd c (by omega:n-1≤n) hVo hVb ha
    change G '' U=connectedComponentIn (f^[n-(n-1)] ⁻¹' V) (G a) at e
    rw [show n-(n-1)=1 by omega,iterate_one] at e
    rw [e]
    exact subset_antisymm (connectedComponentIn_subset _ _)
      ((critical_preimage_connected hd c hVo hVc hcV).subset_connectedComponentIn
        (by change f (G a)∈V; rw [hFG];exact ha) subset_rfl)
  let E1:={z:ℂ // z∈U∧F z=y}
  let E2:={w:ℂ // f w=y}
  let g:E1→E2:=fun z=>⟨G z.1,(hFG z.1).trans z.2.2⟩
  have hg:Bijective g := by
    refine ⟨?_,?_⟩
    · intro x z he
      apply Subtype.ext
      exact hGi x.2.1 z.2.1 (congrArg Subtype.val he)
    · intro w
      have hw:w.1∈f⁻¹' V := by change f w.1∈V;rw [w.2];exact hy
      rw [←hGImg] at hw
      obtain ⟨z,hz,he⟩:=hw
      have heF:F z=y := by rw [←hFG z,he];exact w.2
      exact ⟨⟨z,hz,heF⟩,Subtype.ext he⟩
  exact (Nat.card_congr (Equiv.ofBijective g hg)).trans
    (criticalIter_fiber_natCard d (by omega) c y hyn)

/-- The same exact d count at every regular marked boundary value
in any actual intermediate critical-value component. -/
theorem value_phase_boundary_fiber_natCard {d n:ℕ} (hd:2≤d) (c:ℂ) (hn:0<n)
    {V:Set ℂ} (hVo:IsOpen V) (hVc:IsPreconnected V)
    (hVb:Bornology.IsBounded V) (hVf:IsPreconnected Vᶜ) (hcV:c∈V)
    {a:ℂ} (ha:(criticalIter d c)^[n] a∈V)
    (hAvoid:∀ z∈connectedComponentIn (((criticalIter d c)^[n])⁻¹' V) a,
      ∀ i<n-1,(criticalIter d c)^[i] z≠0)
    {q:ℂ} (hq:q∈closure V) (hReg:q∉criticalValueSet d c n)
    (hTrace:TauCeti.IsPreconnectedApproachAt V q) :
    Nat.card {z:ℂ // z∈closure (connectedComponentIn (((criticalIter d c)^[n])⁻¹' V) a) ∧
      (criticalIter d c)^[n] z=q}=d := by
  have hqneq:q≠c := by
    have he:=not_mem_criticalValueSet_iff.mp hReg 1 one_pos hn
    simpa [criticalOrbit_one_of_pos (by omega:0<d)] using he
  obtain ⟨N,hN,hE⟩ := boundary_fiber_local_equiv hd c n hVo hq hReg hTrace (a:=a)
  have hN' : N∩({c}:Set ℂ)ᶜ∈𝓝 q :=
    inter_mem hN (isClosed_singleton.isOpen_compl.mem_nhds hqneq)
  obtain ⟨y,hy,hyV⟩ := mem_closure_iff_nhds.mp hq _ hN'
  obtain ⟨e⟩ := hE y ⟨hyV,hy.1⟩
  exact (Nat.card_congr e).trans
    (value_phase_fiber_natCard hd c hn hVo hVc hVb hVf hcV ha hAvoid hyV hy.2)

end GeneralMultibrot.ActualBoundaryFiberCount
