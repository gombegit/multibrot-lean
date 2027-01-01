/- Recovery reconstruction: true upper class bound by a *local*
fiber count in a single actual enlarged island, independent of the
global degree of the sewn return. -/
module
public import GeneralMultibrot.ActualALUpperDownProjection
public import GeneralMultibrot.ActualPrimitiveUpperEndAndLiftChain
public import GeneralMultibrot.ActualPrimitiveProperLiftClasses
@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped Classical unitInterval
open GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitiveProperClassEquiv
open GeneralMultibrot.ActualPrimitiveUpperMarkedEnds
open GeneralMultibrot.ActualPrimitiveProperLiftClasses
open GeneralMultibrot.ActualALUpperProperSegments
open GeneralMultibrot.PrimitiveProperHomotopyTails
namespace GeneralMultibrot.ActualALUpperClassLiftCount
set_option maxHeartbeats 3300000
variable {X Y S T ι:Type}[TopologicalSpace X][T2Space X][FirstCountableTopology X]
  [TopologicalSpace Y][TopologicalSpace S][TopologicalSpace T]
variable (E:MarkedEnds X ι)(q:X→Y)(hCov:IsCoveringMap q)
variable (F:X→S)(v:Y→T)(G:S→T)(hF:Continuous F)(hInj:Injective F)
variable (hComm:∀x,G (F x)=v (q x))

include hCov hF hInj hComm in
/-- Same actual local island for all starting classes, their common
projected target path, and one actual fiber sample. Uniform proper
homotopy gives the starting mark even for classes approaching their
own collars at different decay rates. -/
theorem actual_upper_class_lift_count(i:ι)(V:Set T)(x₀:S)
    («I»:Set S)(hI:«I»=connectedComponentIn (G⁻¹' V) x₀)
    (hNear:MapsTo F (E.near (some i)) «I»)
    (B:Set (USeg E))(β:B→Rep E)(hβ:∀z,mk E (β z)=z.val)
    (hSrc:∀z,(β z).src=i)
    (γ:ActualALUpperProperSegments.J→Y)
    (hProj:∀z,PHom (q∘(β z).path) γ)
    (hLow:∃r>0,∀t:ActualALUpperProperSegments.J,(t:ℝ)<r→v (γ t)∈V)
    (n:ℕ)(hFib:∀y:T,(«I»∩G⁻¹'{y}).encard≤n):
    B.encard≤n:=by
  letI : PreconnectedSpace ActualALUpperProperSegments.J := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioo
  obtain ⟨r,hr,hR⟩:=hLow
  obtain ⟨t₀,ht₀,_⟩:=choose_small hr one_pos
  have hLift(z:B):∃L:unitInterval×ActualALUpperProperSegments.J→X,
      IsProperMap L∧(∀t,L (0,t)=(β z).path t)∧(∀t,q (L (1,t))=γ t):=by
    obtain ⟨W,hW,hW0,hW1⟩:=hProj z
    obtain ⟨L,hL,hL0,hLE⟩:=proper_cover_homotopy_lift hCov (β z).proper.continuous hW hW0
    exact ⟨L,hL,hL0,fun t=>(hLE 1 t).trans (hW1 t)⟩
  choose L hL hL0 hL1 using hLift
  let ψ(z:B):ActualALUpperProperSegments.J→X:=fun t=>L z (1,t)
  have hψC(z:B):Continuous (ψ z):=(hL z).continuous.comp (continuous_const.prodMk continuous_id)
  have hψH(z:B):PHom (β z).path (ψ z):=⟨L z,hL z,hL0 z,fun t=>rfl⟩
  have hψNear(z:B):∃s>0,∀t:ActualALUpperProperSegments.J,(t:ℝ)<s→F (ψ z t)∈«I»:=by
    obtain ⟨s,hs,hS⟩:=(β z).start
    obtain ⟨a,ha,hA⟩:=proper_uniform_low E.near E.openNear E.disj E.compact E.exhaust (hL z) (some i)
      ⟨s,hs,fun t ht=>by rw[hL0];simpa only [hSrc z] using hS t ht⟩
    exact ⟨a,ha,fun t ht=>hNear (hA 1 t ht)⟩
  have hAt(z:B):F (ψ z t₀)∈«I»:=by
    obtain ⟨s,hs,hS⟩:=hψNear z
    obtain ⟨t,ht,ht'⟩:=choose_small hs hr
    have hIn:F (ψ z t)∈«I»:=hS t ht
    have hPath:∀u:ActualALUpperProperSegments.J,(u:ℝ)<r→F (ψ z u)∈G⁻¹'V:=by
      intro u hu
      change G (F (L z (1,u)))∈V
      rw[hComm,hL1]
      exact hR u hu
    have hCC:=low_tail_same_component (hF.comp (hψC z)) hPath ht' ht₀
    rw[hI] at hIn ⊢
    rw[connectedComponentIn_eq hIn]
    exact hCC
  let eval:B→↥(«I»∩G⁻¹'{v (γ t₀)}):=fun z=>⟨F (ψ z t₀),hAt z,by
    change G (F (L z (1,t₀)))=v (γ t₀)
    rw[hComm,hL1]⟩
  have hEval:Injective eval:=by
    intro z z' he
    have hAtEq:ψ z t₀=ψ z' t₀:=hInj (congrArg Subtype.val he)
    have hEq:=hCov.eq_of_comp_eq (hψC z) (hψC z')
      (funext fun t=>(hL1 z t).trans (hL1 z' t).symm) t₀ hAtEq
    have hHom:PHom (β z).path (β z').path:=phom_trans (hψH z) (hEq ▸ phom_symm (hψH z'))
    apply Subtype.ext
    rw[←hβ z,←hβ z']
    exact Quotient.sound hHom
  exact (ENat.card_le_card_of_injective (f:=eval) hEval).trans (hFib _)
end GeneralMultibrot.ActualALUpperClassLiftCount
