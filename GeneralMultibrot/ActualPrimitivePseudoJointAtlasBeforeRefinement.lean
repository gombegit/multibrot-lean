/- Literal corrected pseudo-map center/old atlas/primary bands are
all fixed before a single common physical refinement k is chosen.
The actual compact PartTower, not holomorphic Green coordinates,
provides the exact old-label equivalences. SOURCE-ONLY. -/
module
public import GeneralMultibrot.ActualPrimitivePartTowerOldLabels
public import GeneralMultibrot.CenterPrimitiveConnector
public import GeneralMultibrot.ActualPrimitivePseudoUniformCoreCutoff
public import GeneralMultibrot.ActualPrimitivePseudoClosedComponents
public import GeneralMultibrot.ActualPrimitivePseudoCoreParts
public import GeneralMultibrot.CanonicalPhysicalDomainTopology
public import GeneralMultibrot.ActualPrimitiveLiteralBaseAtlas
public import GeneralMultibrot.ActualPrimitiveCenterBufferPreselectionRecovery
public import GeneralMultibrot.ActualPrimitivePrimaryBandPreselection
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric Bornology
open scoped Classical BigOperators
open GeneralMultibrot
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.ActualPrimitiveCycleIndex
open GeneralMultibrot.ActualPrimitivePseudoMarkedTower GeneralMultibrot.ActualPrimitivePseudoMarkedTower.PseudoMarked
open GeneralMultibrot.ActualPrimitivePseudoMarkedCover GeneralMultibrot.ActualPrimitivePseudoOriginalCoreComponents
open GeneralMultibrot.ActualPrimitivePseudoUniformCoreCutoff GeneralMultibrot.ActualPrimitivePseudoClosedComponents
open GeneralMultibrot.ActualPrimitivePseudoCoreParts GeneralMultibrot.ActualPrimitivePseudoRegularCover
open GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap GeneralMultibrot.ActualPrimitiveMarkedCollapse
open GeneralMultibrot.ActualPrimitivePartTowerOldLabels GeneralMultibrot.ActualPrimitiveLiteralBaseAtlas
open GeneralMultibrot.ActualPrimitiveOriginalAtlasFamily GeneralMultibrot.ActualPrimitiveCenterBufferPreselectionRecovery
open GeneralMultibrot.ActualPrimitivePrimaryBandPreselection GeneralMultibrot.ActualPrimitiveCanonicalQuadJointEnds
namespace GeneralMultibrot.ActualPrimitivePseudoJointAtlasBeforeRefinement
set_option maxHeartbeats 6500000
variable {d p τ:ℕ}[NeZero p]{a c:ℂ}{φ:ℂ≃ₜℂ}{Tm:ℕ→PseudoMarked d p c φ}
variable (Rf:RefiningPseudoMarks Tm)(hd:2≤d)
variable {U:Set ℂ}{K:Fin p→Set ℂ}
variable (Cphys:PhysicalHoles U K)
variable (hK:∀i:ZMod p,(Tm 0).K i=K (phase i))
variable (P:PartTower (criticalIter d a) (GeneralMultibrot.CenterPrimitiveConnector.phaseDisks d p a))
variable (Q:PartTower (criticalIter d c∘φ) (⋃i,K i))
variable (MH:MarkedParts (criticalIter d a) (criticalIter d c∘φ) (GeneralMultibrot.CenterPrimitiveConnector.phaseDisks d p a) (⋃i,K i) P Q)
variable {Ps:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
variable (H:Sys (physicalDomain U K) (physicalF U K) Ps h)
variable {ψ θ:Fin p→ℂ→ℂ}(hExt:∀i,ExteriorPair (K i) (ψ i) (θ i))
variable (hUE:∀i,UniversalEnd (physicalDomain U K) (𝓝ˢ (K i)) (θ i) (Ps (some i)) (h (some i)))
variable (Ex:EndExhaustion (U:=U) (K:=K) Ps h)
variable {m:ℕ}{arcs:Fin m→Arc Ps h}(D:MeasuredCanonicalFamily H arcs)
variable {q:ℕ}(Eold:Fin q≃↥(PseudoMarked.level (Tm 0) (τ*p)))
def G(j:Fin q):Set ℂ:=pseudoOriginalCore (τ:=τ) (Eold j)
def Wold(j:Fin q):Set ℂ:=(Eold j).val
/-- All refinement choices are literal and belong to the same actual
corrected measured diagram, fixed compact marked partitions, and same
center labels. The band's finite integer cutoff never enters a width
constant. -/
structure Prior where
  base:Fin (Q.P 0).n≃Fin p
  base_eq:∀i,(Q.P 0).E i=K (base i)
  top:Fin q≃Fin (Q.P (τ*p)).n
  top_eq:∀j,G (τ:=τ) Eold j=(Q.P (τ*p)).E (top j)
  label:∀t:(Fin (τ*p+1)),↥(oldLabels Q (G (τ:=τ) Eold) t)≃Fin (Q.P t).n
  label_eq:∀(t:Fin (τ*p+1))(i:↥(oldLabels Q (G (τ:=τ) Eold) t)),
    (Q.P t).E (label t i)=G (τ:=τ) Eold i.val
  buffer:∀t:Fin (τ*p+1),Buffer (fun j:Fin (Q.P t).n=>(P.P t).E ((MH.e t).symm j)) (Q.P t).E (MH.k t)
  atlas:∀t:(Fin (τ*p+1)),Atlas Q t ((criticalIter d c∘φ)^[t.val]⁻¹'U)
  atlas_zero:atlas 0=(by simpa only [Fin.val_zero,iterate_zero,preimage_id] using baseAtlas Q base base_eq Cphys H Ex hExt hUE)
  prim:Fin p↪Fin q
  prim_eq:∀i,G (τ:=τ) Eold (prim i)=K i
  bands:∀u:Horiz H D,Bands H D (Wold (τ:=τ) Eold) prim u
  band_low:∀u:Horiz H D,∀x∈Icc (0:ℝ) (D.X u.val),∀y∈Ioc (0:ℝ) (bands u).δ,
    D.q u.val ((x:ℂ)+y*I)∈(buffer 0).V (base.symm (src H D u))
  band_high:∀u:Horiz H D,∀x∈Icc (0:ℝ) (D.X u.val),∀y∈Ico (1-(bands u).δ) (1:ℝ),
    D.q u.val ((x:ℂ)+y*I)∈(buffer 0).V (base.symm (dst H D u))
  bound:ℕ
  cutoff:∀k≥bound,∀j:Fin q,∀x (hx:x∈G (τ:=τ) Eold j),
    closure (pseudoRefinedDisk (τ:=τ) Rf (Eold j) x hx k).val⊆refineNeighborhood H D (Wold (τ:=τ) Eold) prim bands j∧
      ∀t:(Fin (τ*p+1)),∀hj:j∈oldLabels Q (G (τ:=τ) Eold) t,
      closure (pseudoRefinedDisk (τ:=τ) Rf (Eold j) x hx k).val⊆(buffer t).V (label t ⟨j,hj⟩)∧
      closure (pseudoRefinedDisk (τ:=τ) Rf (Eold j) x hx k).val⊆(atlas t).lowPlan.V (label t ⟨j,hj⟩)

include hd in
/-- Different anchors of one true compact original core give the
same literal refined inverse component. No independent fine disk
can depend on the chosen anchor. -/
theorem actual_pseudo_same_refined_anchor(Y:(Tm 0).level (τ*p))(x y:ℂ)
    (hx:x∈pseudoOriginalCore Y)(hy:y∈pseudoOriginalCore Y)(k:ℕ):
    pseudoRefinedDisk (τ:=τ) Rf Y x hx k=pseudoRefinedDisk (τ:=τ) Rf Y y hy k:=by
  have hS:pseudoOriginalCore Y⊆(Tm k).pre (τ*p) ((Tm 0).over Y):=
    fun z hz=>core_mem Rf k ((Tm 0).over Y) hz.2
  have hY:y∈connectedComponentIn ((Tm k).pre (τ*p) ((Tm 0).over Y)) x:=
    (actual_pseudo_original_inverse_core (τ:=τ) Rf hd Y).2.1.subset_connectedComponentIn hx hS hy
  apply Subtype.ext
  exact connectedComponentIn_eq hY

include hd in
theorem actual_pseudo_refined_in_original(Y:(Tm 0).level (τ*p))(x:ℂ)
    (hx:x∈pseudoOriginalCore Y)(k:ℕ):
    (pseudoRefinedDisk (τ:=τ) Rf Y x hx k).val⊆Y.val:=by
  obtain ⟨i,z,hz,hY⟩:=Y.property
  have hi:(Tm 0).over Y=i:=((Tm 0).actual_over_iff hd Y i).2
    (by rw[hY];exact (Tm 0).actual_iterate_component_onto hd (τ*p) i z hz)
  change connectedComponentIn ((Tm k).pre (τ*p) ((Tm 0).over Y)) x⊆Y.val
  rw[hi,hY]
  exact (connectedComponentIn_mono x (preimage_mono (B_antitone Rf i (Nat.zero_le k)))).trans
    (connectedComponentIn_eq (hY ▸ hx.1)).symm.le

include hd in
/-- The literal fine disks are in bijection with the original compact
cores, preserving labels even with ramification. -/
theorem actual_pseudo_refined_equiv(hJ:∀i,TauCeti.IsJordanDomain ((Tm 0).B i))
    (hDis:Pairwise (Disjoint on fun i=>closure ((Tm 0).B i)))(k:ℕ):
    ∃E:↥(PseudoMarked.level (Tm 0) (τ*p))≃↥(PseudoMarked.level (Tm k) (τ*p)),
      ∀Y,∀x (hx:x∈pseudoOriginalCore Y),pseudoRefinedDisk (τ:=τ) Rf Y x hx k=E Y:=by
  classical
  let x(Y:(Tm 0).level (τ*p)):ℂ:=((actual_pseudo_original_inverse_core (τ:=τ) Rf hd Y).2.2.2.1).nonempty.choose
  have hx(Y:(Tm 0).level (τ*p)):x Y∈pseudoOriginalCore Y:=
    ((actual_pseudo_original_inverse_core (τ:=τ) Rf hd Y).2.2.2.1).nonempty.choose_spec
  let e(Y:(Tm 0).level (τ*p)): (Tm k).level (τ*p):=pseudoRefinedDisk Rf Y (x Y) (hx Y) k
  have hi:Injective e:=by
    intro Y W hY
    by_contra hn
    have hz:x Y∈(e Y).val:=mem_connectedComponentIn (core_mem Rf k _ (hx Y).2)
    have hzW:x Y∈(e W).val:=by rw[←hY];exact hz
    change x Y∈(pseudoRefinedDisk Rf W (x W) (hx W) k).val at hzW
    have hZ:x Y∈W.val:=actual_pseudo_refined_in_original Rf hd W (x W) (hx W) k hzW
    exact disjoint_left.1 (actual_pseudo_level_closed_disjoint (M:=Tm 0) (n:=(τ*p)) hd hJ hDis hn)
      (subset_closure (hx Y).1) (subset_closure hZ)
  have hs:Surjective e:=by
    intro W
    obtain ⟨Y,_,hY⟩:=actual_pseudo_refined_disk_has_old_core (τ:=τ) Rf hd k W
    exact ⟨Y,hY (x Y) (hx Y)⟩
  exact ⟨Equiv.ofBijective e ⟨hi,hs⟩,fun Y z hz=>actual_pseudo_same_refined_anchor Rf hd Y z (x Y) hz (hx Y) k⟩

variable (hConn:∀i,IsPreconnected (K i))(hFull:∀i,IsPreconnected (K i)ᶜ)(hNon:∀i,(K i).Nontrivial)
variable (hJ:∀i,TauCeti.IsJordanDomain ((Tm 0).B i))
variable (hDis:Pairwise (Disjoint on fun i=>closure ((Tm 0).B i)))
variable (hUb:IsBounded U)(hUs:IsSimplyConnected U)
variable (hChart:∀t:(Fin (τ*p+1)),∀i:Fin (P.P t).n,∃E:ℂ≃ₜℂ,E '' closedBall 0 1=(P.P t).E i)
variable (hJoint:∀i,JointEnds (h (arcs i).e) (D.R i).lo (D.R i).hi (D.R i).W (D.R i).Φ)
include Rf hd Cphys hK Q MH hExt hUE Ex hConn hFull hNon hJ hDis hUb hUs hChart hJoint in
theorem actual_pseudo_joint_atlas_before_refinement:
    Nonempty (Prior (τ:=τ) Rf Cphys P Q MH H hExt hUE Ex D Eold):=by
  classical
  let Pbase:Parts (ActualPrimitiveFiniteMarkedPartMap.core (criticalIter d c∘φ) (⋃i,K i) 0):={
    n:=p
    E:=K
    compact:=Cphys.compact
    connected:=hConn
    full:=hFull
    nontriv:=hNon
    disj:=fun _ _ hn=>Cphys.disj _ _ hn
    whole:=by
      simp only[ActualPrimitiveFiniteMarkedPartMap.core,iterate_zero,preimage_id]
      ext z;constructor
      · intro hz;obtain ⟨i,hi⟩:=mem_iUnion.1 hz;exact ⟨i.val,i.isLt,hi⟩
      · rintro ⟨i,hi,hz⟩;exact mem_iUnion.2 ⟨⟨i,hi⟩,hz⟩ }
  obtain ⟨Ebase,hBase⟩:=actual_part_relabel (Q.P 0) Pbase
  let ABase:=baseAtlas Q Ebase hBase Cphys H Ex hExt hUE
  have hTop:ActualPrimitiveFiniteMarkedPartMap.core (criticalIter d c∘φ) (⋃i,K i) (τ*p)=⋃Y:(Tm 0).level (τ*p),pseudoOriginalCore Y:=by
    have he:(⋃i:ZMod p,(Tm 0).K i)=⋃i:Fin p,K i:=by
      ext z;constructor
      · intro hz;obtain ⟨i,hi⟩:=mem_iUnion.1 hz;exact mem_iUnion.2 ⟨phase i,hK i ▸ hi⟩
      · intro hz;obtain ⟨i,hi⟩:=mem_iUnion.1 hz
        exact mem_iUnion.2 ⟨ZMod.finEquiv p i,by rw[hK,phase,(ZMod.finEquiv p).symm_apply_apply];exact hi⟩
    rw[ActualPrimitiveFiniteMarkedPartMap.core,←he]
    exact actual_pseudo_original_core_union (τ:=τ) (M:=Tm) hd
  have hGeo(j:Fin q):IsCompact (G (τ:=τ) Eold j)∧IsPreconnected (G (τ:=τ) Eold j)∧IsPreconnected (G (τ:=τ) Eold j)ᶜ∧(G (τ:=τ) Eold j).Nontrivial:=
    (let h:=actual_pseudo_original_inverse_core (τ:=τ) Rf hd (Eold j);⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩)
  have hGd:Pairwise (Disjoint on G (τ:=τ) Eold):=by
    intro i j hn
    apply (actual_pseudo_level_closed_disjoint (M:=Tm 0) (n:=(τ*p)) hd hJ hDis (Eold.injective.ne hn)).mono
    · exact inter_subset_left.trans subset_closure
    · exact inter_subset_left.trans subset_closure
  let Pt:Parts (ActualPrimitiveFiniteMarkedPartMap.core (criticalIter d c∘φ) (⋃i,K i) (τ*p)):={
    n:=q
    E:=G (τ:=τ) Eold
    compact:=fun j=>(hGeo j).1
    connected:=fun j=>(hGeo j).2.1
    full:=fun j=>(hGeo j).2.2.1
    nontriv:=fun j=>(hGeo j).2.2.2
    disj:=hGd
    whole:=by
      rw[hTop]
      ext z;constructor
      · intro hz;obtain ⟨Y,hY⟩:=mem_iUnion.1 hz
        exact ⟨(Eold.symm Y).val,(Eold.symm Y).isLt,by rw[G,Eold.apply_symm_apply];exact hY⟩
      · rintro ⟨j,hj,hz⟩;exact mem_iUnion.2 ⟨Eold ⟨j,hj⟩,hz⟩ }
  obtain ⟨top,hTopEq⟩:=actual_part_relabel Pt (Q.P (τ*p))
  choose lab hLab using fun t:(Fin (τ*p+1))=>actual_old_label_equiv Q (G (τ:=τ) Eold) top hTopEq t.val (Nat.le_of_lt_succ t.isLt)
  have hBuf(t:(Fin (τ*p+1))):Nonempty (Buffer (fun j:Fin (Q.P t).n=>(P.P t).E ((MH.e t).symm j)) (Q.P t).E (MH.k t)):=by
    apply actual_center_buffer
    · exact fun j=>(P.P t).compact _
    · exact fun i j hij=>(P.P t).disj (fun h=>hij ((MH.e t).symm.injective h))
    · exact fun j=>hChart t _
    · intro j V hV hD
      exact MH.endB t j V hV hD
  let B(t:(Fin (τ*p+1))):Buffer (fun j:Fin (Q.P t).n=>(P.P t).E ((MH.e t).symm j)) (Q.P t).E (MH.k t):=Classical.choice (hBuf t)
  have hUc:IsConnected U:=hUs.isPathConnected.isConnected
  have hUf:IsPreconnected Uᶜ:=bounded_simplyConnected_full Cphys.openU hUs hUb
  have hHost(t:ℕ):IsOpen ((criticalIter d c∘φ)^[t]⁻¹'U)∧IsBounded ((criticalIter d c∘φ)^[t]⁻¹'U)∧IsSimplyConnected ((criticalIter d c∘φ)^[t]⁻¹'U):=by
    obtain ⟨ho,hc,hb,hf⟩:=actual_pseudo_full_preimage_geometry hd (Tm 0).φ0 Cphys.openU hUc hUb hUf t
      (fun z hz=>by
        obtain ⟨k,hk,rfl⟩:=hz
        have hm:(criticalIter d c∘φ)^[k] 0∈(Tm 0).K (k:ZMod p):=by simpa only[zero_add] using (Tm 0).core_iter k 0 (Tm 0).zero
        exact Cphys.sub _ (hK _ ▸ hm))
    have hUnb:¬IsBounded ((criticalIter d c∘φ)^[t]⁻¹'U)ᶜ:=fun he=>NormedSpace.unbounded_univ ℝ ℂ (by simpa only[union_compl_self] using hb.union he)
    have hHull:TauCeti.filledHull ((criticalIter d c∘φ)^[t]⁻¹'U)=(criticalIter d c∘φ)^[t]⁻¹'U:=TauCeti.filledHull_eq_self hf hUnb
    exact ⟨ho,hb,TauCeti.isSimplyConnected_of_filledHull_subset ho hc hHull.le⟩
  have hSub(t:ℕ):ActualPrimitiveFiniteMarkedPartMap.core (criticalIter d c∘φ) (⋃i,K i) t⊆(criticalIter d c∘φ)^[t]⁻¹'U:=preimage_mono (iUnion_subset Cphys.sub)
  let At(t:(Fin (τ*p+1))):Atlas Q t ((criticalIter d c∘φ)^[t.val]⁻¹'U):=
    Fin.cases (by simpa only[Fin.val_zero,iterate_zero,preimage_id] using ABase)
      (fun j:Fin (τ*p)=>(actual_original_level_atlas Q j.succ ((criticalIter d c∘φ)^[j.succ.val]⁻¹'U)
          ABase.holes.two (hHost j.succ).1 (hHost j.succ).2.1 (hHost j.succ).2.2 (hSub j.succ)).some) t
  obtain ⟨older,hOlder⟩:=actual_part_into_top Q 0 (τ*p) (Nat.zero_le _)
  let prim:Fin p↪Fin q:=(Ebase.symm.toEmbedding.trans older).trans top.symm.toEmbedding
  have hPrim(i:Fin p):G (τ:=τ) Eold (prim i)=K i:=by
    calc
      G (τ:=τ) Eold (prim i) = (Q.P (τ*p)).E (top (prim i)) := hTopEq (prim i)
      _ = (Q.P (τ*p)).E (older (Ebase.symm i)) :=
        congrArg (Q.P (τ*p)).E (top.apply_symm_apply (older (Ebase.symm i)))
      _ = (Q.P 0).E (Ebase.symm i) := hOlder (Ebase.symm i)
      _ = Pbase.E (Ebase (Ebase.symm i)) := hBase (Ebase.symm i)
      _ = K i := congrArg Pbase.E (Ebase.apply_symm_apply i)
  have hOld(j:Fin q):G (τ:=τ) Eold j⊆Wold (τ:=τ) Eold j:=inter_subset_left
  have hOpen(j:Fin q):IsOpen (Wold (τ:=τ) Eold j):=((Tm 0).level_geometry hd (τ*p) (Eold j)).1
  -- Choose one band BEFORE the finite refinement, inside BOTH the
  -- old positive contour and the actual base marking buffer.
  let Wplus(j:Fin q):Set ℂ:=Wold (τ:=τ) Eold j∩⋂i:Fin p,⋂(_h:prim i=j),(B 0).V (Ebase.symm i)
  have hPlusOpen(j:Fin q):IsOpen (Wplus j):=(hOpen j).inter
    (isOpen_iInter_of_finite (fun i=>isOpen_iInter_of_finite (fun _=>(B 0).Vopen (Ebase.symm i))))
  have hPlusOld(j:Fin q):G (τ:=τ) Eold j⊆Wplus j:=by
    intro z hz
    refine ⟨hOld j hz,mem_iInter.2 fun i=>mem_iInter.2 fun hij=>?_⟩
    apply (B 0).Vcore (Ebase.symm i)
    have hi:(Q.P 0).E (Ebase.symm i)=K i:=by
      rw[hBase,Ebase.apply_symm_apply]
    have hz':z∈(Q.P 0).E (Ebase.symm i):=by
      rw[hi,←hPrim i,hij]
      exact hz
    exact hz'
  let Bplus(u:Horiz H D):Bands H D Wplus prim u:=
    (actual_bands H D hJoint (G (τ:=τ) Eold) Wplus prim hPrim hPlusOld hPlusOpen u).some
  let bands(u:Horiz H D):Bands H D (Wold (τ:=τ) Eold) prim u:=
    ⟨(Bplus u).δ,(Bplus u).δpos,(Bplus u).δsmall,
      fun x hx y hy=>((Bplus u).low x hx y hy).1,
      fun x hx y hy=>((Bplus u).high x hx y hy).1⟩
  let V(j:Fin q):Set ℂ:=refineNeighborhood H D (Wold (τ:=τ) Eold) prim bands j∩
    ⋂t:(Fin (τ*p+1)),⋂hj:j∈oldLabels Q (G (τ:=τ) Eold) t, (B t).V (lab t ⟨j,hj⟩)∩(At t).lowPlan.V (lab t ⟨j,hj⟩)
  have hVo(j:Fin q):IsOpen (V j):=
    (actual_refine_target H D (G (τ:=τ) Eold) (Wold (τ:=τ) Eold) prim hPrim hOld hOpen bands j).1.inter
      (isOpen_iInter_of_finite fun t=>isOpen_iInter_of_finite fun hj=>
        ((B t).Vopen _).inter ((At t).lowPlan.openV _))
  have hVg(j:Fin q):G (τ:=τ) Eold j⊆V j:=by
    intro z hz
    refine ⟨(actual_refine_target H D (G (τ:=τ) Eold) (Wold (τ:=τ) Eold) prim hPrim hOld hOpen bands j).2 hz,?_⟩
    apply mem_iInter.2
    intro t
    apply mem_iInter.2
    intro hj
    have hh:z∈(Q.P t).E (lab t ⟨j,hj⟩):=(hLab t ⟨j,hj⟩).symm ▸ hz
    exact ⟨(B t).Vcore _ hh,(At t).lowPlan.core _ hh⟩
  let x(j:Fin q):ℂ:=(hGeo j).2.2.2.nonempty.choose
  have hx(j:Fin q):x j∈G (τ:=τ) Eold j:=(hGeo j).2.2.2.nonempty.choose_spec
  choose n hn using fun j=>actual_pseudo_refined_disk_eventually_inside (τ:=τ) Rf hd
    (Eold j) (x j) (hx j) (hVo j) (hVg j)
  let bound:=∑j,n j
  refine ⟨{
    base:=Ebase
    base_eq:=hBase
    top:=top
    top_eq:=hTopEq
    label:=lab
    label_eq:=hLab
    buffer:=B
    atlas:=At
    atlas_zero:=by rfl
    prim:=prim
    prim_eq:=hPrim
    bands:=bands
    band_low:=by
      intro u x hx y hy
      have hm:=((Bplus u).low x hx y hy).2
      exact mem_iInter.1 (mem_iInter.1 hm (src H D u)) rfl
    band_high:=by
      intro u x hx y hy
      have hm:=((Bplus u).high x hx y hy).2
      exact mem_iInter.1 (mem_iInter.1 hm (dst H D u)) rfl
    bound:=bound
    cutoff:=?_}⟩
  intro k hk j z hz
  have hj:n j≤bound:=Finset.single_le_sum (fun i _=>Nat.zero_le (n i)) (Finset.mem_univ j)
  have hIn:=hn j k (hj.trans hk)
  rw[←actual_pseudo_same_refined_anchor Rf hd (Eold j) z (x j) hz (hx j) k] at hIn
  refine ⟨fun w hw=>(hIn hw).1,?_⟩
  intro t ht
  exact ⟨fun w hw=>(mem_iInter.1 (mem_iInter.1 (hIn hw).2 t) ht).1,
    fun w hw=>(mem_iInter.1 (mem_iInter.1 (hIn hw).2 t) ht).2⟩
end GeneralMultibrot.ActualPrimitivePseudoJointAtlasBeforeRefinement
