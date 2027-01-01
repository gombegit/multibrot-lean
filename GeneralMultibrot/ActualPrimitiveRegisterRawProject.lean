/- Register a retained literal raw crossing in the actual original
marked Atlas, and its SAME compact center representative, via the
actual inverse marked homeomorphism. This obtains the nontrivial
canonical Arc and exact full marking class from physical RawData;
no projected support or arbitrary radius is stored as a premise. -/
module
public import GeneralMultibrot.ActualPrimitiveLiteralProjectBoth
public import GeneralMultibrot.ActualPrimitiveCanonicalRawMarking
public import GeneralMultibrot.ActualPrimitiveRawMarkedClassIff
@[expose] public section
noncomputable section
open Set Function Topology Metric Filter
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveCanonicalProperClass
open GeneralMultibrot.RouteArcCount GeneralMultibrot.PrimitiveKahnSource
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery (J I₀)
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery (disk broad ext)
open GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
open GeneralMultibrot.ActualPrimitiveOriginalAtlasFamily
open GeneralMultibrot.ActualPrimitiveLiteralProjectField
open GeneralMultibrot.ActualPrimitiveProjectedCompactClass
open GeneralMultibrot.ActualPrimitiveCompactKahnClass
open GeneralMultibrot.ActualPrimitiveCanonicalRawMarking
open GeneralMultibrot.ActualPrimitiveCompactTrivialReflection
open GeneralMultibrot.ActualPrimitiveRawMarkedClassIff
open GeneralMultibrot.ActualPrimitiveBoundedClassRecovery (Y)
open GeneralMultibrot.ActualPrimitiveTrimClassReflection (fullIncl)
open GeneralMultibrot.ActualPrimitiveDetouredTowerClass (phom_map_homeo)
open GeneralMultibrot.ActualPrimitivePHomJoinRecovery
namespace GeneralMultibrot.ActualPrimitiveRegisterRawProject
set_option maxHeartbeats 4000000
variable {F G:ℂ→ℂ}{K L:Set ℂ}{P:PartTower F K}{Q:PartTower G L}
variable (M:MarkedParts F G K L P Q)(t:ℕ)(V:Set ℂ)
variable (At:Atlas Q t ((G^[t])⁻¹'V))
variable {η:Type*}(E:η→ℂ≃ₜℂ)(hE:core F K (0+t)=⋃i,disk E i)
variable (γ:C(I₀,ℂ))
structure SourceDatum where
  proper:Proper (⋃i,disk E i) γ
  arc:Arc At.P At.h
  marked:MarkedPath (Y:=physicalDomain ((G^[t])⁻¹'V) (Q.P t).E) arc
  rectangle:Rec arc
  left:Fin (Q.P t).n
  right:Fin (Q.P t).n
  e_eq:arc.e=some left
  f_eq:arc.f=some right
  nontrivial:¬PTriv marked.path
  sourceClass:PHom ((M.H (0+t)).symm∘fullSourceIncl (Q:=Q) t V∘marked.path)
    (sourceCoreHomeo t E hE∘actualGap E γ proper)

def localMark:↥((core G L (0+t))ᶜ)≃ₜext E:=
  (M.H (0+t)).symm.trans (sourceCoreHomeo t E hE).symm
variable {X:Set ℂ}(O:ℂ≃ₜℂ)(r:ℝ)
variable (hY:Y O (K:=core G L (0+t))=physicalDomain ((G^[t])⁻¹'V) (Q.P t).E)
variable (T:↥(Y O (K:=core G L (0+t)))≃ₜX)(B:η→ℝ)(hX:X⊆Y O (K:=core G L (0+t)))
variable {i j:η}{A₀ A₁:ℂ≃ₜℂ}{r₀ r₁:ℝ}
variable (u:RawData O r T E B (localMark M t E hE) hX i j A₀ A₁ r₀ r₁)
variable (hγ:Proper (⋃i,disk E i) γ)
variable (hComp:PHom (markPath O E (localMark M t E hE) u.canonical.path) (actualGap E γ hγ))
variable (hNon:¬PTriv u.path)
variable (l m:Fin (Q.P t).n)
variable (hL:∀W:Set ℂ,IsOpen W→(Q.P t).E l⊆W→∃δ>0,∀z:J,(z:ℝ)<δ→(u.canonical.path z:ℂ)∈W)
variable (hR:∀W:Set ℂ,IsOpen W→(Q.P t).E m⊆W→∃δ>0,∀z:J,1-δ<(z:ℝ)→(u.canonical.path z:ℂ)∈W)
include hγ hComp hNon hL hR in
theorem actual_register_raw_project:
    ∃S:SourceDatum M t V At E hE γ,S.marked.path=Homeomorph.setCongr hY∘u.canonical.path:=by
  let e:=Homeomorph.setCongr hY
  let a:=e∘u.canonical.path
  let T':↥(physicalDomain ((G^[t])⁻¹'V) (Q.P t).E)≃ₜX:=e.symm.trans T
  have he:T'∘a=T∘u.canonical.path:=by
    funext z;change T (e.symm (e (u.canonical.path z)))=T (u.canonical.path z);rw [e.symm_apply_apply]
  have hCont:Continuous a:=e.continuous.comp u.canonical.cont
  have hClass:PHom (T'∘a) u.path:=he.symm ▸ u.trimClass
  obtain ⟨b,C,hbE,hbF,hPath⟩:=actual_canonical_raw_marking At.holes At.H At.Ex At.lowPlan.low T' a hCont u.path
    hClass hNon l m hL hR
  have hNT:¬PTriv C.path:=by
    intro hT
    rw [hPath] at hT
    exact hNon (ptriv_congr (phom_symm hClass) (ptriv_push T' hT))
  obtain ⟨R'⟩:=exists_rec At.H GeneralMultibrot.CanonicalQuadIntegral.quadMap b
  have hF:=phom_map_homeo (sourceCoreHomeo t E hE) hComp
  have hSame:(sourceCoreHomeo t E hE)∘markPath O E (localMark M t E hE) u.canonical.path=
      (M.H (0+t)).symm∘fullSourceIncl (Q:=Q) t V∘C.path:=by
    rw [hPath]
    funext z
    change (sourceCoreHomeo t E hE) ((sourceCoreHomeo t E hE).symm ((M.H (0+t)).symm
      (fullIncl O (u.canonical.path z))))=(M.H (0+t)).symm (fullSourceIncl (Q:=Q) t V (a z))
    rw [Homeomorph.apply_symm_apply]
    congr 1
  rw [hSame] at hF
  exact ⟨⟨hγ,b,C,R',l,m,hbE,hbF,hNT,hF⟩,hPath⟩
end GeneralMultibrot.ActualPrimitiveRegisterRawProject
#print axioms GeneralMultibrot.ActualPrimitiveRegisterRawProject.actual_register_raw_project
