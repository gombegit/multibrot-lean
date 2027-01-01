/-
The two true thin inverse bouquets at q and 2q, both at the
same selected long physical return time p*s. Their four fat
neighbors survive the genuine thin pruning because the
actual absolute periodic value residues differ from its
special pruned residue. The thin target is exactly one
indexed next-stage physical flower. Source-only recovery.
-/
module
public import GeneralMultibrot.ActualDLOriginalNestedPruningStrips
public import GeneralMultibrot.ActualDLOriginalFatObstaclePalette
public import GeneralMultibrot.ActualDLTwoThinChainSelection
public import GeneralMultibrot.ActualDLThinTargetFlowerIndex
public import GeneralMultibrot.ActualDLPhysicalChainTreeMembership
@[expose] public section
noncomputable section
open Set Function Topology Complex
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRArbitraryPrefixGeometry GeneralMultibrot.ActualGRArbitraryBaseTower
open GeneralMultibrot.ActualDLStageGeometry GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualDLPhysicalMarkContext GeneralMultibrot.ActualDLContextFatBundle
open GeneralMultibrot.ActualDLContextDeeperThinChain GeneralMultibrot.ActualDLContextChainAttachments
open GeneralMultibrot.ActualDLRelativeTargetPhaseIndices GeneralMultibrot.ActualDLThinTargetFlowerIndex
open GeneralMultibrot.ActualDLTwoThinChainSelection GeneralMultibrot.ActualDLPhysicalChainTreeMembership
open GeneralMultibrot.ActualDLPhysicalNoSpiralRegistry GeneralMultibrot.ActualDLPreimageAttachment
open GeneralMultibrot.ActualDLPhysicalFatComponents GeneralMultibrot.ActualDLMaximalPruning
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualLittleFillProperties
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalBoettcher
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option autoImplicit false
set_option maxHeartbeats 4500000

theorem actual_DL_cast_return_fill {d m n:ℕ}{c:ℂ}
    (he:m=n)(R:MarkedReturnData d m c):
    littleFill (he ▸ R : MarkedReturnData d n c).L=littleFill R.L:=by subst n;rfl

/-- Both selected whole thin obstacles and their exact same
target label; no re-selection of their global fine-component
names is permitted downstream. -/
structure OriginalThinComponents {d n p q r s:ℕ}{hd:2≤d}{c:ℂ}
    {O:MarkedReturnData d p c}{N:MarkedReturnData d (p*q) c}
    {Z:MarkedReturnData d ((p*q)*r) c}
    (F:OriginalFatStagePacket (hd:=hd) O N)(k:Fin p)
    {B K Ephys:Set ℂ}(Tr:OriginalPrunedTargets (n:=n) O N Z F k B) where
  target:Fin (p*q)
  targetVal:target.val=(q-1)*p+k.val
  targetIn:actualFlower Z.L target⊆Tr.Tn
  E:Fin 2→Set ℂ
  geom:∀v,E v⊆(F.C k).H.symm ''(F.fat k).R (thinIndex q v)∧
    IsCompact (E v)∧IsConnected (E v)∧IsPreconnected (E v)ᶜ∧(E v).Nontrivial∧
    AttachedMarked hd c Tr.y' (E v)
  physicalIn:∀v,E v⊆Ephys∧E v⊆K∩((criticalIter d c)^[p*s])⁻¹'Tr.Tn
  comp:∀v,∀z∈E v,E v=connectedComponentIn (((criticalIter d c)^[p*s])⁻¹'actualFlower Z.L target) z
  disj:Disjoint (E 0) (E 1)
  neighbor:∀v:Fin 4,(F.C k).H.symm ''(F.fat k).R (fatIndex q v)⊆K∩((criticalIter d c)^[p*s])⁻¹'Tr.Tn
  contacts:∀v:Fin 2,ThinPhysicalContacts hd c (K∩((criticalIter d c)^[p*s])⁻¹'Tr.Tn) (E v)
    (fun j=>(F.C k).H.symm ''(F.fat k).R (fatIndex q j))

/-- Construct the true two middle bouquets. The proof uses
exactly the same normalized fat chain, relative depth s and
physical periodic enlarged component as the chosen AL leaf. -/
theorem actual_original_thin_components {d n p q r s:ℕ}{hd:2≤d}{c:ℂ}{ED:ExteriorData d}
    {O:MarkedReturnData d p c}{N:MarkedReturnData d (p*q) c}
    (Z:MarkedReturnData d ((p*q)*r) c)
    (F:OriginalFatStagePacket (hd:=hd) O N)(k:Fin p)
    {B K Ephys:Set ℂ}(Tr:OriginalPrunedTargets (n:=n) O N Z F k B)
    (hED:∀c,ED.chart c=parameterPhi d hd c)(hc:c∈RepellingInfinite d)
    (hq:2≤q)(hr:2≤r)(hs:q∣s)(hs':3*q+10≤s)
    (hNZ:littleFill Z.L⊆littleFill N.L)(hNO:littleFill N.L⊆littleFill O.L)
    (hNest:∀l:Fin ((p*q)*r),Tr.level.W l⊆F.level.W ⟨l.val%(p*q),Nat.mod_lt _ F.level.pos⟩)
    {x:ℂ}(hE:Ephys=connectedComponentIn (((criticalIter d c)^[p*s])⁻¹'actualFlower N.L k) x)
    (hBase:actualFlower N.L k⊆Ephys)(hEn:Ephys.Nonempty)(hEK:Ephys⊆K):
    Nonempty (OriginalThinComponents (s:=s) (K:=K) (Ephys:=Ephys) F k Tr):=by
  classical
  let f:=criticalIter d c
  let Rf:=f^[p*s]
  let C:=F.C k
  let Fat:=F.fat k
  let P:ℕ→Set ℂ:=fun j=>C.H.symm ''Fat.R j
  let b:=actualFlower N.L k
  have hp:0<p:=F.per.1
  have hq0:0<q:=by omega
  have hr0:0<r:=by omega
  let i:=middlePhase hp hq0 k
  let Z':MarkedReturnData d (p*(q*r)) c:=Nat.mul_assoc p q r ▸ Z
  have hZeq:littleFill Z'.L=littleFill Z.L:=actual_DL_cast_return_fill (Nat.mul_assoc p q r) Z
  have hZsub:littleFill Z'.L⊆littleFill N.L:=hZeq ▸ hNZ
  let G:Level (n:=p*(q*r)) hd c Tr.y' Tr.A' Tr.B' (f ''littleFill Z'.L):=by
    rw [hZeq,←Nat.mul_assoc];exact Tr.level
  have hAP:(phaseAngle Tr.A')^(d^(p*(q*r)))=phaseAngle Tr.A':=by rw [←Nat.mul_assoc];exact Tr.phaseFixed
  have hAM:∀l:ℕ,0<l→(phaseAngle Tr.A')^(d^l)=phaseAngle Tr.A'→p*(q*r)≤l:=by
    rw [←Nat.mul_assoc];exact Tr.phaseMinimal
  have hN:littleFill N.L⊆littleFill C.P.L:=by rw [(F.ctx k).1,F.Pfill];exact hNO
  have hL:C.J ''littleFill N.L=littleFill F.L.L:=by rw [(F.ctx k).2.1];exact F.Limg
  have hx:criticalIter d F.a (Fat.V 1).x=Fat.α:=by rw [←Fat.Vzero];exact Fat.step 0
  let Q:=⋃j:Fin r,f^[(q*r-1+q*j.val)*p+C.i.val+1] ''littleFill Z'.L
  obtain ⟨hQ,hThin⟩:=actual_context_deeper_thin_chain ED hED C hc F.ha hq hr N Z' hN hZsub F.L hL
    G Tr.per hAP hAM Fat.αK Fat.firstLittle Fat.αFix hx Fat.firstNe
    Fat.Rzero (fun j=>⟨(Fat.Rgeo j).1,(Fat.Rgeo j).2.1⟩) (fun j=>(Fat.Rgeo j).2.2.2)
    (fun j z hz=>(Fat.Rwin j j le_rfl hz).2) Fat.Rstep Fat.Rcritical
    Fat.Rtouch (show (Fat.V (0+1)).x=(Fat.V 1).x from rfl)
  have hCi:C.i=k:=(F.ctx k).2.2.2
  have hRet:=GeneralMultibrot.ActualLittlePhaseHomeomorph.actual_return_image_little_fill hd Z'.L Z'.component Z'.connected Z'.bounded Z'.zero
  have hQeq:Q=actualFlower Z.L i:=by
    dsimp [Q,i]
    rw [hCi]
    exact actual_relative_thin_target_flower_eq hp hq0 hr0 Z'.L Z.L hZeq.symm hRet k
  have hQb:actualFlower Z.L i⊆b:=by
    intro z hz
    obtain ⟨a,w,hw,rfl⟩:=mem_iUnion.1 hz
    have hNret:=GeneralMultibrot.ActualLittlePhaseHomeomorph.actual_return_image_little_fill hd N.L N.component N.connected N.bounded N.zero
    let j:Fin q:=⟨q-1,by omega⟩
    have hExp:a.val*(p*q)+i.val+1=j.val*p+k.val+1+(p*q)*a.val:=by dsimp[i,middlePhase,j];ring
    have hIm:f^[a.val*(p*q)+i.val+1] ''littleFill N.L=f^[j.val*p+k.val+1] ''littleFill N.L:=by
      rw [hExp,iterate_add,image_comp,actual_return_cycle_image N.L hNret]
    exact mem_iUnion.2 ⟨j,hIm ▸ mem_image_of_mem _ (hNZ hw)⟩
  have hQT:actualFlower Z.L i⊆Tr.Tn:=by
    intro z hz
    have hTf:=Tr.baseRetained (hQb hz)
    obtain ⟨a,w,hw,rfl⟩:=mem_iUnion.1 hz
    let l:=a.val*(p*q)+i.val
    exact Tr.thinMaterial l ⟨⟨f w,mem_image_of_mem _ hw,by rw [←iterate_succ_apply]⟩,hTf⟩
  have hDis:∀a b,a+2≤b→Disjoint (P a) (P b):=fun _ _ h=>Set.disjoint_image_of_injective C.H.symm.injective (Fat.Rdisjoint _ _ h)
  have hThin':∀a t:ℕ,0<a→0<t→
    ∃W:Set ℂ,W⊆P t∧IsCompact W∧IsConnected W∧IsPreconnected Wᶜ∧W.Nontrivial∧
      AttachedMarked hd c Tr.y' W∧
      (∀z∈W,W=connectedComponentIn ((f^[p*(t+q*a)])⁻¹'actualFlower Z.L i) z)∧
      ∃S T:RaySector hd c,S.x≠T.x∧S.x∈W∧T.x∈W∧P (t-1)⊆S.reg∧P (t+1)⊆T.reg∧
        Disjoint W S.reg∧Disjoint W T.reg∧closure S.reg∩W={S.x}∧closure T.reg∩W={T.x}∧
        Disjoint (P (t-1)) W∧Disjoint (P (t+1)) W:=by
    intro a t ha ht
    obtain ⟨W,hWP,hWK,hWc,hWd,hWf,hWn,hAtt,hComp,hSide⟩:=hThin a t ha ht
    exact ⟨W,hWP,hWc,hWd,hWf,hWn,hAtt,fun z hz=>by simpa only [←hQeq] using hComp z hz,hSide⟩
  obtain ⟨Tn,hTn,hTnd,hContacts⟩:=actual_two_thin_chain_selection hq hs (by omega:2*q<s) P hDis hThin'
  obtain ⟨hOld,hP⟩:=actual_original_fat_pieces_in_selected F k s hE hBase hEn
  have hTnE(v:Fin 2):Tn v⊆Ephys:=(hTn v).1.trans (hP _ (by fin_cases v <;> simp [thinIndex] <;> omega))
  have hTW(v:Fin 2):Tn v⊆K∩Rf⁻¹'Tr.Tn:=by
    intro z hz
    have hu:=((hTn v).2.2.2.2.2.2 z hz)
    exact ⟨hEK (hTnE v hz),hQT (connectedComponentIn_subset (((criticalIter d c)^[p*s])⁻¹'actualFlower Z.L i) z (hu ▸ hz))⟩
  let J:ℕ→Fin (p*q):=fun t=>targetPhase hp hq0 k (q-1+(s-t))
  have hTarget(t:ℕ):targetPetal C N (s-t)=f^[(J t).val] ''(f ''littleFill N.L):=by
    have h:=actual_relative_target_phase_image hp hq0 N.L
      (GeneralMultibrot.ActualLittlePhaseHomeomorph.actual_return_image_little_fill hd N.L N.component N.connected N.bounded N.zero) k (q-1+(s-t))
    unfold targetPetal
    rw [hCi,h,image_image]
    rfl
  have hNe(t:Fin 4):(J (fatIndex q t)).val≠i.val:=by
    have h0:=GeneralMultibrot.ActualDLAutomaticPrunedMaterial.actual_relative_chain_neighbor_residue hp hq k hs (show q∣q from dvd_rfl) (by omega:0<q) (by omega:q+1≤s)
    have h1:=GeneralMultibrot.ActualDLAutomaticPrunedMaterial.actual_relative_chain_neighbor_residue hp hq k hs (show q∣2*q from by rw [Nat.mul_comm];exact dvd_mul_right q 2)
      (by omega:0<2*q) (by omega:2*q+1≤s)
    fin_cases t
    · exact h0.1
    · exact h0.2
    · exact h1.1
    · exact h1.2
  have hNeighbor(t:Fin 4):P (fatIndex q t)⊆K∩Rf⁻¹'Tr.Tn:=by
    let j:=fatIndex q t
    have hjs:j≤s:=by dsimp[j];fin_cases t <;> simp [fatIndex] <;> omega
    have hDiff:(J j).val%(p*q)≠i.val%(p*q):=by rw [Nat.mod_eq_of_lt (J j).isLt,Nat.mod_eq_of_lt i.isLt];exact hNe t
    rw [Tr.thinEq]
    apply actual_neighbor_chain_in_thin_source F.level Tr.level hNest i.val (J j).val hDiff ((hP j hjs).trans hEK)
    rw [Fat.physicalImage j s hjs,hTarget j]
    exact fun z hz=>⟨hz,Tr.baseRetained (by rw [←hTarget j] at hz;exact actual_original_target_petal_in_flower F k _ hz)⟩
  refine ⟨⟨i,rfl,hQT,Tn,?_,fun v=>⟨hTnE v,hTW v⟩,
    fun v=>(hTn v).2.2.2.2.2.2,hTnd,hNeighbor,fun v=>Classical.choice (hContacts _ hNeighbor v)⟩⟩
  intro v
  exact ⟨(hTn v).1,(hTn v).2.1,(hTn v).2.2.1,(hTn v).2.2.2.1,(hTn v).2.2.2.2.1,(hTn v).2.2.2.2.2.1⟩

end GeneralMultibrot.ActualALMeasuredSelection
