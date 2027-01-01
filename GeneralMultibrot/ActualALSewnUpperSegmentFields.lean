/- Recovery reconstruction: true upper proper classes, literal
lower projection, and local Galois island lift cardinality.
The only geometric inputs are the same actual endpoint tails and
actual marked representative. No whole global degree multiplier. -/
module
public import GeneralMultibrot.ActualALSewnUpperSourceProjection
public import GeneralMultibrot.ActualALUpperClassLiftCount
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open scoped Classical
open GeneralMultibrot GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualALSewnRegularCover GeneralMultibrot.ActualALSewnDiscreteBase
open GeneralMultibrot.ActualALSewnUpperFrameLabels GeneralMultibrot.ActualALSewnUpperCollarGeometry
open GeneralMultibrot.ActualALSewnUpperArch GeneralMultibrot.PrimitiveActualGaloisAction
open GeneralMultibrot.PrimitiveActualGaloisFactor GeneralMultibrot.ActualALSewnUpperFullTails
open GeneralMultibrot.ActualALUpperProperSegments GeneralMultibrot.ActualALUpperDownProjection
open GeneralMultibrot.ActualALUpperClassLiftCount GeneralMultibrot.ActualALUpperSegmentAction
open GeneralMultibrot.ActualPrimitiveSourceSegmentClasses GeneralMultibrot.ActualPrimitiveProjectedSegmentClasses
open GeneralMultibrot.ActualPrimitiveProperClassEquiv GeneralMultibrot.ActualPrimitiveCanonicalHomotopyIff
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitiveCanonicalProperClass
open GeneralMultibrot.PrimitivePhysicalCyclicScale GeneralMultibrot.ActualMonodromyQA
open GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.RouteArcCount
open GeneralMultibrot.PrimitiveActualLocalMonodromy (commonLocal)
namespace GeneralMultibrot.ActualALSewnUpperSegmentFields
set_option maxHeartbeats 3000000
variable {d t e p τ m:ℕ}[NeZero p]{c:ℂ}{Y Y' K K':Set ℂ}
variable {A:FilledEnd Y K}{B:FilledEnd Y' K'}
variable {R:MarkedReturn A B ((criticalIter d c)^[t]) e}{D:RegularData R}{w:target R}
variable {M:LocalMarks (p:=p) (τ:=τ) D w}
variable (Q:UpperCollars D w M)
variable [LocallyPathConnectedSpace (target R)]
variable {n:ℕ}(u:Fin (n+1)≃Sheet w)
variable {X:Type}[TopologicalSpace X][T2Space X][FirstCountableTopology X]
variable (E:MarkedEnds X (Isl Q (GeneralMultibrot.PrimitiveActualGaloisFactor.projection u)))
variable {Zs:Set ℂ}{Ns:Option (Fin m)→Filter ℂ}{Ps:Option (Fin m)→ℂ→ℂ}{hs:Option (Fin m)→ℝ}
variable (Hs:Sys Zs Ns Ps hs)(Ls:LowSystem Hs)
variable (F:X→Zs)(hF:IsCoveringMap F)(hFp:IsProperMap F)
variable (Es:Fin m≃Disk D w M)
variable (hStart:∀β:Rep E,∀ε>0,∃r>0,∀t:ActualALUpperProperSegments.J,(t:ℝ)<r→
    (F (β.path t):ℂ)∈Ps (some ((downIndex Q u Es) β.src)) '' S ε)
variable (hFinish:∀β:Rep E,∀ε>0,∃r>0,∀t:ActualALUpperProperSegments.J,1-r<(t:ℝ)→
    (F (β.path t):ℂ)∈Ps (β.tgt.map (downIndex Q u Es)) '' S ε)
def frameSdown:USeg E→Seg Hs Ls:=sdown Hs Ls E F hF hFp (downIndex Q u Es) hStart hFinish

theorem actual_frame_sdown_src(s:USeg E):
    Es (src Hs Ls (frameSdown Q u E Hs Ls F hF hFp Es hStart hFinish s))=down Q u (uSrc E s):=by
  rw[frameSdown,actual_sdown_src,downIndex,Equiv.apply_symm_apply]

theorem actual_frame_sdown_tgt(s:USeg E):
    (tgt Hs Ls (frameSdown Q u E Hs Ls F hF hFp Es hStart hFinish s)).map Es=
      (uTgt E s).map (down Q u):=by
  rw[frameSdown,actual_sdown_tgt]
  cases uTgt E s <;> simp[downIndex]

variable {Z:Set ℂ}{N:Option (Fin p)→Filter ℂ}{P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
variable (H:Sys Z N P h)(L:LowSystem H)(q:Zs→Z)(hq:IsProperMap q)
variable (qU:X→Z)(hQU:IsCoveringMap qU)(hComm:∀x,qU x=q (F x))
variable (J₀:X→Regular u)(hJc:Continuous J₀)(hJi:Injective J₀)
variable (v:Z→target R)(hV:∀x,(GeneralMultibrot.PrimitiveActualGaloisFactor.projection u) (J₀ x)=v (qU x))
variable {Ar:Type}(b:Ar→Arc P h)(hneq:∀α β,α≠β→¬(b α).Eqv (b β))
variable (hZo:IsOpen Z)
variable (hCompact:∀C:Set Z,IsCompact C→∀i,(Subtype.val '' C)ᶜ∈N i)
variable (hNear:∀I:Isl Q (GeneralMultibrot.PrimitiveActualGaloisFactor.projection u),MapsTo J₀ (E.near (some I)) I.2.val)
variable (hLow:∀(I:Isl Q (GeneralMultibrot.PrimitiveActualGaloisFactor.projection u)) α (h:(b α).e=some (phase I.1)) (γ:MarkedPath (Y:=Z) (b α)),
    ∃r>0,∀t:ActualALUpperProperSegments.J,(t:ℝ)<r→v (γ.path t)∈Q.large I.1)

include hQU J₀ hJc hJi v hV hComm hCompact hNear hLow in
theorem actual_frame_class_lift_budget(I:Isl Q (GeneralMultibrot.PrimitiveActualGaloisFactor.projection u))(α:Ar)
    (hα:(b α).e=some (phase I.1)):
    {s:USeg E|uSrc E s=I∧
      proj Hs Ls H L q hq b hneq hZo (frameSdown Q u E Hs Ls F hF hFp Es hStart hFinish s)=some α}.encard≤
        Nat.card (commonLocal D.cover (M.x I.1) (M.γ I.1)):=by
  let B₀:Set (USeg E):={s|uSrc E s=I∧
    proj Hs Ls H L q hq b hneq hZo (frameSdown Q u E Hs Ls F hF hFp Es hStart hFinish s)=some α}
  change B₀.encard≤_
  rcases B₀.eq_empty_or_nonempty with hempty|hn
  · rw[hempty,encard_empty];exact bot_le
  let β:B₀→Rep E:=fun z=>Quotient.out z.val
  have hβ(z:B₀):ActualALUpperProperSegments.mk E (β z)=z.val:=Quotient.out_eq _
  have hSrc(z:B₀):(β z).src=I:=by
    have h:=z.property.1
    rw[←hβ z] at h
    exact h
  have hM(z:B₀):∃γ:MarkedPath (Y:=Z) (b α),PHom (qU∘(β z).path) γ.path:=by
    let s:=lowerRep Hs Ls E F hF hFp (downIndex Q u Es) (β z) (hStart _) (hFinish _)
    have h:=z.property.2
    rw[←hβ z] at h
    change rawProj Hs Ls q b s=some α at h
    obtain ⟨γ,hγ⟩:=(rawProj_some_iff Hs Ls H L q b hneq hZo s α).1 h
    have he:q∘s.path=qU∘(β z).path:=funext fun t=>(hComm ((β z).path t)).symm
    exact ⟨γ,he ▸ hγ⟩
  choose γ hγ using hM
  let z₀:B₀:=⟨hn.choose,hn.choose_spec⟩
  let γ₀:=γ z₀
  have hProj(z:B₀):PHom (qU∘(β z).path) γ₀.path:=
    phom_trans (hγ z) (actual_same_arc_phom H (γ z) γ₀ hCompact)
  obtain ⟨x,hx,hI⟩:=I.2.property
  obtain ⟨g,hg⟩:=isl_surj_at Q u I
  have hFib(y:target R):(I.2.val∩(GeneralMultibrot.PrimitiveActualGaloisFactor.projection u)⁻¹'{y}).encard≤Nat.card (commonLocal D.cover (M.x I.1) (M.γ I.1)):=by
    rw[←hg]
    exact actual_isl_fiber_bound Q u I.1 g y
  exact actual_upper_class_lift_count E qU hQU J₀ v (GeneralMultibrot.PrimitiveActualGaloisFactor.projection u) hJc hJi hV I (Q.large I.1) x I.2.val hI
    (hNear I) B₀ β hβ hSrc γ₀.path hProj (hLow I α hα γ₀) _ hFib

end GeneralMultibrot.ActualALSewnUpperSegmentFields
