/- Source-only corrected-map integration; not a post-recovery kernel lock. -/
/- Exact upper proper-class cardinal bound from one actual common
projected target arc. Initial low components stay fixed through
true proper homotopy, and all lifted representatives are counted
at a fixed actual physical fiber point inside the enlarged island. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoUpperSegmentProjection
public import GeneralMultibrot.ActualPrimitivePHomJoinRecovery
public import GeneralMultibrot.ActualPrimitivePseudoRawUpperChain
public import GeneralMultibrot.ActualPrimitiveProperLiftClasses
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped unitInterval
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitivePseudoPreparedSource GeneralMultibrot.ActualPrimitivePseudoThinFactorSurface
open GeneralMultibrot.ActualPrimitivePseudoMarkedCover GeneralMultibrot.ActualPrimitivePseudoMarkedTower
open GeneralMultibrot.ActualPrimitivePseudoTargetEndAtlas
open GeneralMultibrot.ActualPrimitivePseudoMarkedCover GeneralMultibrot.ActualPrimitivePseudoUpperMarkedEnds
open GeneralMultibrot.ActualPrimitivePseudoUpperSegmentCore GeneralMultibrot.ActualPrimitivePseudoProperLiftClasses
open GeneralMultibrot.PrimitiveActualRegularCover GeneralMultibrot.PrimitivePhysicalCyclicScale
open GeneralMultibrot.ActualPrimitivePseudoPreparedIslandClamp GeneralMultibrot.ActualPrimitivePseudoRawUpperChain
open GeneralMultibrot.RouteArcCount GeneralMultibrot.PrimitiveCanonicalProperClass GeneralMultibrot.PrimitiveQuantitative
open GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph
open GeneralMultibrot.ActualPrimitivePHomJoinRecovery
open GeneralMultibrot.ActualPrimitiveProperLiftClasses (proper_cover_homotopy_lift)
namespace GeneralMultibrot.ActualPrimitivePseudoUpperCommonLiftCount
set_option maxHeartbeats 3100000
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{hd:2≤d}{U:Set ℂ}{K:Fin p→Set ℂ}{C:PhysicalHoles U K}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{H:Sys (physicalDomain U K) (physicalF U K) P h}
variable {m:ℕ}{a:Fin m→Arc P h}{D:MeasuredCanonicalFamily H a}
variable {κ Λ w Wout Cerr:ℝ}{A:Arcs p κ w Wout Cerr}{b:A.Arc→Arc P h}
variable {hneq:∀α β,α≠β→¬(b α).Eqv (b β)}
variable (Q:PseudoPrepared (τ:=τ) (c:=c) (φ:=φ) (Λ:=Λ) hd C H D A b hneq)
local notation "X₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) Q.O.outer
variable {S:Type}[TopologicalSpace S][T2Space S][FirstCountableTopology S]
variable (G:S→(GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) Q.O.outer))(hG:IsCoveringMap G)(hGp:IsProperMap G)
variable (Ex:EndExhaustion (U:=U) (K:=K) P h)

include hG hGp Ex in
/-- Distinct genuine upper proper segment classes over one common
projected class inject into the actual regular fiber inside their
common enlarged initial island. The sample is chosen once from
the common target arc, not separately for each class. -/
theorem actual_upper_classes_common_target_count (ii:Isl Q G)(B:Set (USeg Q G))
    (β:B→Rep Q G)(hβ:∀z,ActualPrimitivePseudoUpperSegmentCore.mk Q G (β z)=z.val)
    (hI:∀z,startIsl Q G (β z)=ii)
    (γ:J→trimmed H Q.L Q.r)(hγ:Continuous γ)
    (hProj:∀z,PHom (projectionThin Q G ∘ (β z).path) γ)
    (hLow:∃r>0,∀t:J,(t:ℝ)<r→γ t∈endSet Q (some (phase ii.1)))
    (Dg:ℕ)(hFib:∀y:X₀,(ii.2.val∩G ⁻¹' {y}).encard≤Dg):
    B.encard≤Dg:=by
  obtain ⟨r,hr,hR⟩:=hLow
  obtain ⟨t₀,ht₀,_⟩:=GeneralMultibrot.ActualPrimitivePseudoProperLiftClasses.choose_low_time hr one_pos
  let y:X₀:=(targetHomeo Q).symm (γ t₀)
  have hCov:=actual_thin_projection_cover Q G hG hGp
  have hLift(z:B):∃F:unitInterval×J→upperThin Q G,
      IsProperMap F∧(∀t,F (0,t)=(β z).path t)∧
      (∀t,projectionThin Q G (F (1,t))=γ t):=by
    obtain ⟨W,hW,hW0,hW1⟩:=hProj z
    obtain ⟨F,hF,hF0,hFE⟩:=proper_cover_homotopy_lift hCov.1 (β z).proper.continuous hW hW0
    exact ⟨F,hF,hF0,fun t=>(hFE 1 t).trans (hW1 t)⟩
  choose L hL hL0 hLProj using hLift
  let ψ(z:B):J→upperThin Q G:=fun t=>L z (1,t)
  have hψc(z:B):Continuous (ψ z):=(hL z).continuous.comp (continuous_const.prodMk continuous_id)
  have hψH(z:B):PHom (β z).path (ψ z):=⟨L z,hL z,hL0 z,fun t=>rfl⟩
  have hψEnd(z:B):∃s>0,∀t:J,(t:ℝ)<s→(ψ z t).val∈ii.2.val:=by
    have hi:(β z).src=ii.1:=congrArg Sigma.fst (hI z)
    obtain ⟨u,hu,hU⟩:=actual_upper_homotopy_low Q G hG hGp Ex (L z) (hL z) (β z).src
      (by obtain ⟨r,hr,hR⟩:=(β z).start;exact ⟨r,hr,fun t ht=>by rw [hL0];exact hR t ht⟩)
    let q:=min u (startRadius Q G (β z))
    refine ⟨q,lt_min hu (startRadius_pos Q G (β z)),fun t ht=>?_⟩
    have htU:(t:ℝ)<u:=ht.trans_le (min_le_left _ _)
    have htV:(t:ℝ)<startRadius Q G (β z):=ht.trans_le (min_le_right _ _)
    have he:=actual_start_isl_at Q G (β z) t htV
    have hC:=hU t htU
    rw [hL0 z t] at hC
    have heI:=congrArg (fun J:Isl Q G=>J.2.val) ((hI z).symm.trans he)
    rw [heI]
    exact hC
  have hSample(z:B):(ψ z t₀).val∈ii.2.val:=by
    obtain ⟨s,hs,hS⟩:=hψEnd z
    obtain ⟨v,hv,hv'⟩:=ActualPrimitivePseudoProperLiftClasses.choose_low_time hs hr
    have hV:(ψ z v).val∈ii.2.val:=hS v hv
    have hPath:∀t:J,(t:ℝ)<r→(ψ z t).val∈islandRegion Q G ii.1:=by
      intro t ht
      exact true_target_low_inner Q G ii.1 _ (hLProj z t ▸ hR t ht)
    have hComp:=low_tail_same_component (continuous_subtype_val.comp (hψc z)) hPath hv' ht₀
    obtain ⟨x,hx,hC⟩:=ii.2.property
    rw [hC] at hV ⊢
    rw [connectedComponentIn_eq hV]
    exact hComp
  let eval:B→↥(ii.2.val∩G ⁻¹' {y}):=fun z=>⟨(ψ z t₀).val,hSample z,by
    apply Subtype.ext
    change (G (ψ z t₀).val).val=(γ t₀).val
    rw [←actual_thin_projection_coordinate Q G (ψ z t₀),hLProj]⟩
  have hInj:Function.Injective eval:=by
    intro z z' he
    have he':ψ z t₀=ψ z' t₀:=Subtype.ext (congrArg (fun v:↥(ii.2.val∩G ⁻¹' {y})=>v.val) he)
    letI : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioo
    have hEq:=hCov.1.eq_of_comp_eq (hψc z) (hψc z')
      (funext fun t=>(hLProj z t).trans (hLProj z' t).symm) t₀ he'
    have hHom:PHom (β z).path (β z').path:=
      phom_trans (hψH z) (hEq ▸ phom_symm (hψH z'))
    apply Subtype.ext
    rw [←hβ z,←hβ z']
    exact Quotient.sound hHom
  exact (ENat.card_le_card_of_injective (f:=eval) hInj).trans (hFib y)

end GeneralMultibrot.ActualPrimitivePseudoUpperCommonLiftCount
