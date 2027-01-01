/- Construct the actual complete oriented base geometry from its
literal positive measured canonical carrier. One midpoint in each
positive FORWARD physical rectangle is chosen; the reverse orientation
is the literal reverse of the SAME compact center representative.
All disjointness, endpoints, proper classes and nontriviality are
retained on the original actual marked center model. -/
module
public import GeneralMultibrot.ActualPrimitiveBaseCompactNontrivial
public import GeneralMultibrot.ActualPrimitiveRegisteredProject
public import GeneralMultibrot.ActualPrimitiveRawReversal
public import GeneralMultibrot.PrimitiveCanonicalLeafRealization
@[expose] public section
noncomputable section
open Set Function Topology Metric
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveCanonicalProperClass GeneralMultibrot.PrimitiveCanonicalProperNontrivial
open GeneralMultibrot.PrimitiveCanonicalLeafRealization
open GeneralMultibrot.FoliatedRectangleFlow (Bx)
open GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
open GeneralMultibrot.ActualPrimitiveOriginalAtlasFamily GeneralMultibrot.ActualPrimitiveRegisteredProject
open GeneralMultibrot.ActualPrimitiveLiteralProjectField GeneralMultibrot.ActualPrimitiveProjectedCompactClass
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery (disk broad revJ)
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery (J I₀)
open GeneralMultibrot.ActualPrimitiveCompactSpliceRecovery (clos)
open GeneralMultibrot.ActualPrimitiveCompactKahnClass
open GeneralMultibrot.ActualPrimitiveBaseCompactFamily GeneralMultibrot.ActualPrimitiveBaseCompactNontrivial
open GeneralMultibrot.ActualPrimitiveRawReversal (phom_rev clos_rev)
open GeneralMultibrot.RouteArcCount GeneralMultibrot.PrimitiveKahnSource
namespace GeneralMultibrot.ActualPrimitiveOrientedBaseGeometry
set_option maxHeartbeats 6500000
variable {F G:ℂ→ℂ}{K L:Set ℂ}{P:PartTower F K}{Q:PartTower G L}
variable (M:MarkedParts F G K L P Q)(V:Set ℂ)(At:Atlas Q 0 V)
variable (O:ℂ≃ₜℂ)(hO:V=O ''ball 0 1)
variable (E:Fin (P.P 0).n→ℂ≃ₜℂ)(hE:core F K 0=⋃i,disk E i)(hDisk:∀i,disk E i=(P.P 0).E i)
variable (B:Fin (P.P 0).n→ℝ)(hB:∀i,1<B i)(hSep:Pairwise (Disjoint on broad E B))
variable {m:ℕ}(a:Fin m→Arc At.P At.h)(D:MeasuredCanonicalFamily At.H a)
variable {β:Type}[Finite β](b:β→Arc At.P At.h)(X:β→ℝ)(idx:β→Fin m)(forward:β→Bool)(rev:β→β)
variable (hInv:∀α,rev (rev α)=α)(hRev:∀α,idx (rev α)=idx α∧forward (rev α)=!(forward α))
variable (hRep:∀α,b α=if forward α then a (idx α) else (a (idx α)).rev At.H.pos)
variable (hPos:∀α,0<D.X (idx α))(hDist:∀α β,α≠β→¬(b α).Eqv (b β))
variable (lf rf:β→Fin (Q.P 0).n)(hL:∀α,(b α).e=some (lf α))(hR:∀α,(b α).f=some (rf α))
variable (hSwapL:∀α,lf (rev α)=rf α)(hSwapR:∀α,rf (rev α)=lf α)
variable (hComplete:∀c:Arc At.P At.h,c.e≠none→c.f≠none→2<c.wid→∃α,c.Eqv (b α)∧X α=c.wid-2)
structure OrientedMarks where
  mark:β→C(I₀,ℂ)
  geom:BaseGeometry M V X mark
  baseAtlas:geom.atlas=At
  ref_eq:∀α,geom.ref α=by rw [baseAtlas];exact b α
  start:∀α,mark α 0∈disk E ((M.e 0).symm (lf α))
  finish:∀α,mark α 1∈disk E ((M.e 0).symm (rf α))
  proper:∀α,Proper (⋃i,disk E i) (mark α)
  nontrivial:∀α,¬Trivial (⋃i,disk E i) (mark α)
  injective:∀α,Injective (mark α)
  reverse_ne:∀α,rev α≠α
  reverse_eq:∀α,mark (rev α)=revp (mark α)
  disjoint:∀α α',α'≠α→α'≠rev α→Disjoint (range (mark α)) (range (mark α'))
-- Dependent Arc equality is transported without changing its physical path.
def rearc {a b:Arc At.P At.h}(he:a=b)(A:MarkedPath (Y:=physicalDomain V (Q.P 0).E) a):MarkedPath (Y:=physicalDomain V (Q.P 0).E) b:=he ▸ A
@[simp] theorem rearc_path {a b:Arc At.P At.h}(he:a=b)(A:MarkedPath (Y:=physicalDomain V (Q.P 0).E) a):(rearc V At he A).path=A.path:=by subst b;rfl
include hO hE hDisk hB hSep hInv hRev hRep hPos hDist hL hR hSwapL hSwapR hComplete in
theorem actual_oriented_base_geometry:Nonempty (OrientedMarks M V At E b X rev lf rf):=by
  classical
  let σ:Type:={α:β//forward α=true}
  let fwd(α:β):σ:=if hu:forward α=true then ⟨α,hu⟩ else ⟨rev α,by rw [(hRev α).2];cases h:forward α <;> simp_all⟩
  have hFwd(α:β)(h:forward α=true):(fwd α).val=α:=by simp [fwd,h]
  have hBwd(α:β)(h:¬forward α=true):(fwd α).val=rev α:=by simp [fwd,h]
  have hFRev(α:β):fwd (rev α)=fwd α:=by
    apply Subtype.ext
    by_cases h:forward α=true
    · have h':¬forward (rev α)=true:=by rw [(hRev α).2,h];decide
      rw [hBwd _ h',hFwd _ h,hInv]
    · have h':forward (rev α)=true:=by rw[(hRev α).2];cases hf:forward α<;>simp_all
      rw [hFwd _ h',hBwd _ h]
  have hIdx(α:β):idx (fwd α).val=idx α:=by
    by_cases h:forward α=true
    · rw [hFwd _ h]
    · rw [hBwd _ h,(hRev α).1]
  let af:σ→Arc At.P At.h:=fun u=>a (idx u.val)
  have hMid(u:σ):D.X (idx u.val)/2∈Ioo 0 (D.X (idx u.val)):=⟨half_pos (hPos _),half_lt_self (hPos _)⟩
  let AF:∀u:σ,MarkedPath (Y:=physicalDomain V (Q.P 0).E) (af u):=fun u=>markedLeaf At.H D (idx u.val) (hMid u)
  have hRepF(u:σ):b u.val=af u:=by rw [hRep,if_pos u.property]
  let LF:σ→Fin (Q.P 0).n:=fun u=>lf u.val
  let RF:σ→Fin (Q.P 0).n:=fun u=>rf u.val
  have hLF(u:σ):(af u).e=some (LF u):=hRepF u ▸ hL u.val
  have hRF(u:σ):(af u).f=some (RF u):=hRepF u ▸ hR u.val
  have hI(u:σ):Injective (AF u).path:=leaf_injective At.H D (idx u.val) (hMid u)
  have hD:Pairwise (Disjoint on fun u=>range (AF u).path):=by
    intro u v hne
    have hIdxNe:idx u.val≠idx v.val:=by
      intro h
      have he:b u.val=b v.val:=by rw [hRepF,hRepF];change a (idx u.val)=a (idx v.val);rw[h]
      exact hDist _ _ (fun hu=>hne (Subtype.ext hu)) (he ▸ Arc.Eqv.refl _)
    apply disjoint_left.2
    rintro _ ⟨s,rfl⟩ ⟨t,he⟩
    have hu:((AF u).path s:ℂ)∈D.q (idx u.val) ''Bx (D.X (idx u.val)):=
      mem_image_of_mem _ (GeneralMultibrot.CanonicalQuadCore.bx_pt (hMid u) s.property)
    have hv:((AF v).path t:ℂ)∈D.q (idx v.val) ''Bx (D.X (idx v.val)):=
      mem_image_of_mem _ (GeneralMultibrot.CanonicalQuadCore.bx_pt (hMid v) t.property)
    exact disjoint_left.1 (D.rect.disj _ _ hIdxNe) hu ((congrArg (fun z:physicalDomain V (Q.P 0).E=>(z:ℂ)) he) ▸ hv)
  obtain ⟨R⟩:=actual_base_compact_family M V At E hE hDisk B hB hSep af AF LF RF hLF hRF hI hD
  let mark(α:β):C(I₀,ℂ):=if forward α=true then R.compact (fwd α) else revp (R.compact (fwd α))
  have hMarkP(α:β)(h:forward α=true):mark α=R.compact (fwd α):=by simp [mark,h]
  have hMarkN(α:β)(h:¬forward α=true):mark α=revp (R.compact (fwd α)):=by simp [mark,h]
  let MP(α:β):MarkedPath (Y:=physicalDomain V (Q.P 0).E) (b α):=if h:forward α=true then
    rearc V At (show af (fwd α)=b α from by rw [hRep,if_pos h];change a (idx (fwd α).val)=a (idx α);rw[hIdx]) (AF (fwd α))
    else rearc V At (show (af (fwd α)).rev At.H.pos=b α from by rw [hRep,if_neg h];change (a (idx (fwd α).val)).rev At.H.pos=(a (idx α)).rev At.H.pos;rw[hIdx])
      (reverseMarked At.H (AF (fwd α)))
  have hMP(α:β)(h:forward α=true):(MP α).path=(AF (fwd α)).path:=by dsimp [MP];rw [dif_pos h,rearc_path]
  have hMN(α:β)(h:¬forward α=true):(MP α).path=(AF (fwd α)).path∘revJ:=by dsimp [MP];rw [dif_neg h,rearc_path];rfl
  have hp(α:β):Proper (⋃i,disk E i) (mark α):=by
    by_cases h:forward α=true
    · rw[hMarkP _ h];exact R.proper _
    · rw[hMarkN _ h];exact (R.proper _).revp
  have hClass(α:β):PHom ((M.H 0).symm∘fullBaseIncl (Q:=Q) V∘(MP α).path)
      (targetCoreHomeo E hE∘actualGap E (mark α) (hp α)):=by
    by_cases h:forward α=true
    · have he:actualGap E (mark α) (hp α)=actualGap E (R.compact (fwd α)) (R.proper (fwd α)):=by
        funext t;apply Subtype.ext;change mark α (clos t)=R.compact (fwd α) (clos t);rw[hMarkP _ h]
      rw [hMP _ h,he];exact R.markedClass _
    · have he:actualGap E (mark α) (hp α)=actualGap E (R.compact (fwd α)) (R.proper (fwd α))∘revJ:=by
        funext t;apply Subtype.ext;change mark α (clos t)=R.compact (fwd α) (clos (revJ t));rw[hMarkN _ h];simp only[revp_apply,clos_rev]
      rw [hMN _ h,he]
      exact phom_rev (R.markedClass (fwd α))
  have hS(α:β):mark α 0∈disk E ((M.e 0).symm (lf α)):=by
    by_cases h:forward α=true
    · rw[hMarkP _ h];simpa [LF,hFwd α h] using R.start (fwd α)
    · rw[hMarkN _ h];simpa [revp,RF,hBwd α h,hSwapR] using R.finish (fwd α)
  have hT(α:β):mark α 1∈disk E ((M.e 0).symm (rf α)):=by
    by_cases h:forward α=true
    · rw[hMarkP _ h];simpa [RF,hFwd α h] using R.finish (fwd α)
    · rw[hMarkN _ h];simpa [revp,LF,hBwd α h,hSwapL] using R.start (fwd α)
  have hNon(α:β):¬Trivial (⋃i,disk E i) (mark α):=
    actual_base_compact_nontrivial M V At O hO (b α) (MP α) (lf α) (rf α) (hL α) (hR α) E hE (mark α) (hp α) (hClass α)
  have hInj(α:β):Injective (mark α):=by
    by_cases h:forward α=true
    · rw[hMarkP _ h];exact R.inj _
    · rw[hMarkN _ h];exact (R.inj _).comp unitInterval.symm_involutive.injective
  have hRevMark(α:β):mark (rev α)=revp (mark α):=by
    by_cases h:forward α=true
    · have h':¬forward (rev α)=true:=by rw[(hRev α).2,h];decide
      rw[hMarkN _ h',hMarkP _ h,hFRev]
    · have h':forward (rev α)=true:=by rw[(hRev α).2];cases hf:forward α<;>simp_all
      rw[hMarkP _ h',hMarkN _ h,revp_revp,hFRev]
  have hRevNe(α:β):rev α≠α:=by
    intro h;have he:forward (rev α)=!(forward α):=(hRev α).2
    rw[h] at he
    cases h':forward α<;>simp_all
  have hSupport(α:β):range (mark α)=range (R.compact (fwd α)):=by
    by_cases h:forward α=true
    · rw[hMarkP _ h]
    · rw[hMarkN _ h,range_revp]
  have hSepMark:∀α α',α'≠α→α'≠rev α→Disjoint (range (mark α)) (range (mark α')):=by
    intro α α' hne hn
    rw[hSupport,hSupport]
    apply R.disjoint
    intro he
    have he':(fwd α).val=(fwd α').val:=congrArg Subtype.val he
    by_cases h:forward α=true <;> by_cases h':forward α'=true
    · rw[hFwd _ h,hFwd _ h'] at he';exact hne he'.symm
    · rw[hFwd _ h,hBwd _ h'] at he';exact hn ((hInv α').symm.trans (congrArg rev he').symm)
    · rw[hBwd _ h,hFwd _ h'] at he';exact hn he'.symm
    · rw[hBwd _ h,hBwd _ h'] at he';exact hne ((hInv α').symm.trans ((congrArg rev he').symm.trans (hInv α)))
  let Geo:BaseGeometry M V X mark:=⟨At,E,hE,B,hB,hSep,b,MP,hp,hClass,hComplete⟩
  exact ⟨⟨mark,Geo,rfl,fun _=>rfl,hS,hT,hp,hNon,hInj,hRevNe,hRevMark,hSepMark⟩⟩
end GeneralMultibrot.ActualPrimitiveOrientedBaseGeometry
#print axioms GeneralMultibrot.ActualPrimitiveOrientedBaseGeometry.actual_oriented_base_geometry
