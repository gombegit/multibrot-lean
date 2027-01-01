/- Exact same checked generic proper-cover lifting bodies recovered
from ActualPrimitiveProperLiftClasses and
ActualPrimitiveProjectedNontrivial. Relocated solely to isolate the
general topological result from the still-rebuilding polynomial
source counting dependency cone. -/
module
public import GeneralMultibrot.PrimitiveCanonicalProperClass
public import GeneralMultibrot.PrimitiveProperHomotopyTails
@[expose] public section
noncomputable section
open Set Filter Topology Function Metric
open GeneralMultibrot.RouteArcCount GeneralMultibrot.PrimitiveProperHomotopyTails
open GeneralMultibrot.PrimitiveCanonicalProperClass
namespace GeneralMultibrot.ActualPrimitiveProjectedStripNontrivial
set_option maxHeartbeats 3500000
/-- Properness of the lifted homotopy follows from compact images of
compact source sets and closedness of their inverse images. No
unproved properness of a noncompact lift. -/
theorem proper_cover_homotopy_lift {X Y:Type}[TopologicalSpace X][T2Space X][CompactlyCoherentSpace X][TopologicalSpace Y]
    {π:X→Y}(cov:IsCoveringMap π){β:J→X}(hβ:Continuous β)
    {F:unitInterval×J→Y}(hF:IsProperMap F)(h0:∀t,F (0,t)=π (β t)):
    ∃G:unitInterval×J→X,IsProperMap G∧(∀t,G (0,t)=β t)∧∀s t,π (G (s,t))=F (s,t):=by
  let t₀:J:=⟨1/2,by norm_num,by norm_num⟩
  letI:ContractibleSpace J:=(convex_Ioo (0:ℝ) 1).contractibleSpace ⟨t₀.val,t₀.property⟩
  letI:LocallyPathConnectedSpace J:=(convex_Ioo (0:ℝ) 1).locallyPathConnectedSpace
  letI:ContractibleSpace unitInterval:=(convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,by norm_num,by norm_num⟩
  letI:LocallyPathConnectedSpace unitInterval:=(convex_Icc (0:ℝ) 1).locallyPathConnectedSpace
  obtain ⟨G,⟨hG0,hG⟩,_⟩:=cov.existsUnique_continuousMap_lifts ⟨F,hF.continuous⟩ (0,t₀) (β t₀) (h0 t₀).symm
  have hp:IsProperMap G:=by
    refine isProperMap_iff_isCompact_preimage.2 ⟨G.continuous,fun K hK=>?_⟩
    have hComp:=hF.isCompact_preimage (hK.image cov.continuous)
    exact hComp.of_isClosed_subset (hK.isClosed.preimage G.continuous) (fun x hx=>⟨G x,hx,congrFun hG x⟩)
  let f:C(J,Y):=⟨fun t=>F (0,t),hF.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let B:C(J,X):=⟨β,hβ⟩
  let A:C(J,X):=⟨fun t=>G (0,t),G.continuous.comp (continuous_const.prodMk continuous_id)⟩
  obtain ⟨L,⟨hL0,hL⟩,hUniq⟩:=cov.existsUnique_continuousMap_lifts f t₀ (β t₀) (h0 t₀).symm
  have hA:A=L:=hUniq A ⟨hG0,by funext t;exact congrFun hG (0,t)⟩
  have hB:B=L:=hUniq B ⟨rfl,by funext t;exact (h0 t).symm⟩
  have he:A=B:=hA.trans hB.symm
  exact ⟨G,hp,fun t=>congrArg (fun q:C(J,X)=>q t) he,fun s t=>congrFun hG (s,t)⟩

/-- No nontrivial proper class is annihilated by a true covering map.
The proof works for arbitrary compact source obstacles and does not
assume simply connected marked phases. -/
theorem covering_reflects_ptriv {X Y:Type}[TopologicalSpace X][T2Space X][CompactlyCoherentSpace X][TopologicalSpace Y]
    {π:X→Y}(cov:IsCoveringMap π){β:J→X}(hβ:Continuous β)(hT:PTriv (π∘β)):PTriv β:=by
  intro K hK
  obtain ⟨δ,⟨F,hF,hF0,hF1⟩,hAvoid⟩:=hT (π '' K) (hK.image cov.continuous)
  obtain ⟨G,hG,hG0,hGE⟩:=proper_cover_homotopy_lift cov hβ hF hF0
  refine ⟨fun t=>G (1,t),⟨G,hG,hG0,fun _=>rfl⟩,?_⟩
  intro t ht
  exact hAvoid t ⟨G (1,t),ht,(hGE 1 t).trans (hF1 t)⟩

end GeneralMultibrot.ActualPrimitiveProjectedStripNontrivial
#print axioms GeneralMultibrot.ActualPrimitiveProjectedStripNontrivial.covering_reflects_ptriv
