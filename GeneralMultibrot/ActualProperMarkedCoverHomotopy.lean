/-
Private general-degree Multibrot AL S3. A genuine proper homotopy
of an inner-inner path under an actual physical covering has a genuine
proper lift, with the prescribed original lifted path. The entire
open parameter square is lifted coherently; distinct sheet choices
cannot be merged by lifting the homotopy.
-/
module
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Tactic.NormNum

@[expose] public section
open Set Filter Topology Function unitInterval
noncomputable section
namespace GeneralMultibrot.ActualProperMarkedCoverHomotopy
set_option maxHeartbeats 1000000
abbrev J:=Ioo (0:ℝ) 1

/-- Lift an actual proper homotopy through any true covering. Since
its target composite is proper, the continuous lifted homotopy is
proper as well. No finite global covering count is needed here. -/
theorem actual_proper_cover_homotopy_lift {X Y:Type*}[TopologicalSpace X][TopologicalSpace Y]
    [T2Space X][T2Space Y][CompactlyCoherentSpace X]{p:X→Y}(hp:IsCoveringMap p)
    {H:unitInterval×J→Y}(hH:IsProperMap H){α:J→X}(hα:Continuous α)
    (hInit:∀t:J,p (α t)=H (0,t)):
    ∃L:unitInterval×J→X,IsProperMap L∧(∀s t,p (L (s,t))=H (s,t))∧∀t:J,L (0,t)=α t:=by
  let t₀:J:=⟨1/2,by norm_num,by norm_num⟩
  letI:ContractibleSpace J:=(convex_Ioo (0:ℝ) 1).contractibleSpace ⟨t₀.val,t₀.property⟩
  letI:LocallyPathConnectedSpace J:=(convex_Ioo (0:ℝ) 1).locallyPathConnectedSpace
  letI:ContractibleSpace unitInterval:=(convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,by norm_num,by norm_num⟩
  letI:LocallyPathConnectedSpace unitInterval:=(convex_Icc (0:ℝ) 1).locallyPathConnectedSpace
  let HH:C(unitInterval×J,Y):=⟨H,hH.continuous⟩
  obtain ⟨L,⟨hL₀,hL⟩,_⟩:=hp.existsUnique_continuousMap_lifts HH (0,t₀) (α t₀) (hInit t₀)
  have hProp:IsProperMap L:=by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨L.continuous,?_⟩
    intro C hC
    have hK:IsCompact (H ⁻¹'(p '' C)):=hH.isCompact_preimage (hC.image hp.continuous)
    refine hK.of_isClosed_subset (hC.isClosed.preimage L.continuous) ?_
    intro z hz
    exact ⟨L z,hz,congrFun hL z⟩
  have hEq:(fun t:J=>L (0,t))=α:=hp.eq_of_comp_eq (L.continuous.comp (continuous_const.prodMk continuous_id)) hα
    (funext fun t=>(congrFun hL (0,t)).trans (hInit t).symm) t₀ hL₀
  exact ⟨L,hProp,fun s t=>congrFun hL (s,t),congrFun hEq⟩

/-- Two distinct actual lifts of the initial path cannot merge during
one coherent lifted proper homotopy, at any interior parameter. -/
theorem actual_distinct_cover_homotopy_lifts {X Y:Type*}[TopologicalSpace X][TopologicalSpace Y]
    {p:X→Y}(hp:IsCoveringMap p){L M:unitInterval×J→X}(hL:Continuous L)(hM:Continuous M)
    (hComp:p∘L=p∘M){t₀:J}(hSep:L (0,t₀)≠M (0,t₀)):
    ∀z:unitInterval×J,L z≠M z:=by
  letI:ContractibleSpace J:=(convex_Ioo (0:ℝ) 1).contractibleSpace ⟨t₀.val,t₀.property⟩
  letI:ContractibleSpace unitInterval:=(convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,by norm_num,by norm_num⟩
  intro z he
  exact hSep (congrFun (hp.eq_of_comp_eq hL hM hComp z he) (0,t₀))

/-- The genuine proper homotopy transports the complete list of
rectangle-sheet central path lifts bijectively to the actual star-sheet
central path lifts. In the geometric application the latter are exactly
the inverse components counted by `actual_complete_marked_star_sheets`.
The identifying permutation is derived from the coherent physical lift,
not an assumed marking or a chosen combinatorial bijection. -/
theorem actual_proper_sheet_homotopy_equiv {X Y:Type*}[TopologicalSpace X][TopologicalSpace Y]
    [T2Space X][T2Space Y][CompactlyCoherentSpace X]{p:X→Y}(hp:IsCoveringMap p)
    {H:unitInterval×J→Y}(hH:IsProperMap H){m:ℕ}(α β:Fin m→J→X)
    (hα:∀j,Continuous (α j))(hβ:∀j,Continuous (β j))
    (hInit:∀j t,p (α j t)=H (0,t))(hFinal:∀j t,p (β j t)=H (1,t))
    {t₀:J}(hαI:Injective fun j=>α j t₀)
    (hβFull:∀x:X,p x=H (1,t₀)→∃j:Fin m,β j t₀=x):
    ∃E:Fin m≃Fin m,∀i:Fin m,∃L:unitInterval×J→X,IsProperMap L∧
      (∀s t,p (L (s,t))=H (s,t))∧(∀t:J,L (0,t)=α i t)∧∀t:J,L (1,t)=β (E i) t:=by
  classical
  have hLift(i:Fin m):∃L:unitInterval×J→X,IsProperMap L∧
      (∀s t,p (L (s,t))=H (s,t))∧∀t:J,L (0,t)=α i t:=
    actual_proper_cover_homotopy_lift hp hH (hα i) (hInit i)
  choose L hLProp hLProj hLInit using hLift
  have hEnd(i:Fin m):∃j:Fin m,β j t₀=L i (1,t₀):=hβFull _ (hLProj i 1 t₀)
  choose f hf using hEnd
  letI:ContractibleSpace J:=(convex_Ioo (0:ℝ) 1).contractibleSpace ⟨t₀.val,t₀.property⟩
  have hLFinal(i:Fin m):∀t:J,L i (1,t)=β (f i) t:=by
    have hEq:(fun t:J=>L i (1,t))=β (f i):=hp.eq_of_comp_eq
      ((hLProp i).continuous.comp (continuous_const.prodMk continuous_id)) (hβ _)
      (funext fun t=>(hLProj i 1 t).trans (hFinal _ t).symm) t₀ (hf i).symm
    exact congrFun hEq
  have hfi:Injective f:=by
    intro i j he
    by_contra hne
    have hpEq:p∘L i=p∘L j:=by funext z;exact (hLProj i z.1 z.2).trans (hLProj j z.1 z.2).symm
    have hSep:L i (0,t₀)≠L j (0,t₀):=by
      rw [hLInit,hLInit];exact fun h=>hne (hαI h)
    have hEndSep:=actual_distinct_cover_homotopy_lifts hp (hLProp i).continuous (hLProp j).continuous hpEq hSep (1,t₀)
    apply hEndSep
    rw [hLFinal,hLFinal,he]
  exact ⟨Equiv.ofBijective f ⟨hfi,Finite.surjective_of_injective hfi⟩,
    fun i=>⟨L i,hLProp i,hLProj i,hLInit i,hLFinal i⟩⟩

end GeneralMultibrot.ActualProperMarkedCoverHomotopy
