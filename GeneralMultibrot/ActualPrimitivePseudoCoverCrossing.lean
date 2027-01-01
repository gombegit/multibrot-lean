/- Source-only actual corrected primitive Pas. The actual same-frame
   proper-to-closed theorem consumes literal cuts and their existing
   proper homotopy, after exact frame-arch identification. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoUpperSegmentActions
public import GeneralMultibrot.ActualPrimitivePseudoCoverTopo
public import GeneralMultibrot.ActualPrimitivePseudoRimPush
public import GeneralMultibrot.ActualPrimitivePseudoActualDownClosure
public import GeneralMultibrot.PrimitiveProperFromClosedHomotopy
public import GeneralMultibrot.PrimitiveRouteCrossingBridge
public import GeneralMultibrot.ActualPrimitivePseudoActualFrameArchRim
public import GeneralMultibrot.ActualPrimitivePseudoMeasuredFrameFields
public import GeneralMultibrot.RouteTraceCount
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Classical ENNReal Finset
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitivePseudoPreparedSource GeneralMultibrot.ActualPrimitivePseudoMarkedCover
open GeneralMultibrot.ActualPrimitivePseudoPreparedIslandClamp GeneralMultibrot.ActualPrimitivePseudoRawUpperChain
open GeneralMultibrot.ActualPrimitivePseudoActualArch GeneralMultibrot.ActualPrimitivePseudoActualFrameArchRim
open GeneralMultibrot.ActualPrimitivePseudoRetainedGapPasPass GeneralMultibrot.ActualPrimitivePseudoRetainedGapActualFrame
open GeneralMultibrot.ActualPrimitivePseudoPhysicalWk GeneralMultibrot.ActualPrimitivePseudoProperClsCut
open GeneralMultibrot.ActualPrimitivePseudoActualClosedFromProper GeneralMultibrot.ActualPrimitivePseudoPreparedFineFill
open GeneralMultibrot.ActualPrimitivePseudoLiteralUpperSegments GeneralMultibrot.ActualPrimitivePseudoUpperSegmentCore
open GeneralMultibrot.ActualPrimitivePseudoThinFactorSurface GeneralMultibrot.ActualPrimitivePseudoGaloisFrame
open GeneralMultibrot.ActualPrimitivePseudoFrameChart GeneralMultibrot.ActualPrimitivePseudoFrameDeck
open GeneralMultibrot.ActualPrimitivePseudoCountableCharts GeneralMultibrot.ActualPrimitivePseudoSmallIslandLabels
open GeneralMultibrot.PrimitiveActualGaloisFactor GeneralMultibrot.PrimitiveActualGaloisAction
open GeneralMultibrot.ActualPrimitiveCycleIndex
open GeneralMultibrot.PrimitiveQuantitative (Arcs)
open GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.RouteArcCount
open GeneralMultibrot.RoutePunct
open GeneralMultibrot.ActualPrimitivePseudoPhysicalIslandEquiv GeneralMultibrot.ActualPrimitivePseudoRimPush
open GeneralMultibrot.ActualPrimitivePseudoUpperArch GeneralMultibrot.ActualPrimitivePseudoUpperMarkedEnds
open GeneralMultibrot.ActualPrimitivePseudoActualDownClosure GeneralMultibrot.ActualPrimitivePseudoSmallIslandAction
open GeneralMultibrot.PrimitiveProperFromClosedHomotopy
open GeneralMultibrot.ActualPrimitivePseudoLiteralFineEndpoints
open GeneralMultibrot.ActualPrimitivePseudoUpperSegmentActions GeneralMultibrot.ActualPrimitivePseudoUpperSegmentProjection
open GeneralMultibrot.ActualPrimitivePseudoThinEndProjection GeneralMultibrot.PrimitiveRouteCrossingBridge
open GeneralMultibrot.ActualPrimitivePseudoFramePas GeneralMultibrot.RouteFirstHits
open GeneralMultibrot.ActualPrimitivePhysicalGapPaths (toClosed)
open GeneralMultibrot.RouteOrder (rectFact_checked)
open GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph (trimmed)
open GeneralMultibrot.ActualPrimitivePseudoBaseMonodromy (ov)
namespace GeneralMultibrot.ActualPrimitivePseudoCoverCrossing
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 550000
local notation "I₀"=>unitInterval
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{hd:2≤d}{U:Set ℂ}{K:Fin p→Set ℂ}{C:PhysicalHoles U K}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{H:Sys (physicalDomain U K) (physicalF U K) P h}
variable {m:ℕ}{a:Fin m→Arc P h}{D:MeasuredCanonicalFamily H a}
variable {κ Λ w Wout Cerr:ℝ}{A:Arcs p κ w Wout Cerr}{b:A.Arc→Arc P h}
variable {hneq:∀α β,α≠β→¬(b α).Eqv (b β)}
variable (Q:PseudoPrepared (τ:=τ) (c:=c) (φ:=φ) (Λ:=Λ) hd C H D A b hneq)
local instance : MeasurableSpace Q.W.data.Leaf:=Q.W.data.mLeaf
local notation "O₀"=>Q.O.outer
local notation "X₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) O₀
local notation "E₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.E (τ:=τ) O₀
local notation "π₀"=>π (τ:=τ) O₀
local notation "baseX"=>commonPoint (τ:=τ) O₀
local notation "D₀"=>fun i:ZMod p=>small Q i
local notation "B₀"=>fun i:ZMod p=>large Q i (Rbig Q i)
local notation "r₀"=>fun j:Fin p=>Q.r (some j)
local notation "R₀"=>fun j:Fin p=>(Q.r (some j)+Q.L.k (some j))/2
local notation "H₀"=>localGroup (τ:=τ) O₀ hd
local notation "G₀"=>globalGroup (τ:=τ) O₀ hd
variable (Ex:EndExhaustion (U:=U) (K:=K) P h)
variable {nf:ℕ}(u:Fin (nf+1)≃↥(Sheet (τ:=τ) (Q.O.outer)))
local notation "S₀"=>↥(Regular (P:=π₀) (x₀:=baseX) (m:=nf) u)
local notation "g₀"=>projection (P:=π₀) (x₀:=baseX) (m:=nf) u
local notation "f₀"=>factor (P:=π₀) (x₀:=baseX) (m:=nf) u
local notation "e₀"=>factDegree O₀ hd u
local notation "J₀"=>Island (G:=g₀) D₀
local notation "L₀"=>Q.W.data.Leaf×Fin e₀
variable (W:FrameData (Q.O.outer) hd u)
local instance : LocallyPathConnectedSpace X₀:=(targetOpen (τ:=τ) O₀).locallyPathConnectedSpace
local notation "gP"=>actual_frame_projection_proper O₀ hd u W
local notation "hFin"=>islands_fin (τ:=τ) O₀ hd u
local notation "hComp"=>fun z:S₀=>projection_factor (P:=π₀) (x₀:=baseX) (m:=nf) u z
local notation "AF"=>fineArch Q Ex W.projCover hFin
local notation "AC"=>actualArch O₀ hd C H Q.L Ex r₀ R₀ (hr_midpoint Q) (hR_midpoint Q)
  Q.fineCore (actual_prepared_fine_fill Q) Q.hFr u W
variable (T:ℕ→Chart (factor (P:=(π (τ:=τ) (Q.O.outer))) (x₀:=(commonPoint (τ:=τ) (Q.O.outer))) (m:=nf) u) (factDegree (Q.O.outer) hd u))(hT:∀z:(GeneralMultibrot.ActualPrimitivePseudoMarkedCover.E (τ:=τ) (Q.O.outer)),∃k,z∈(T k).U)(z₀:(↥(Regular (P:=(π (τ:=τ) (Q.O.outer))) (x₀:=(commonPoint (τ:=τ) (Q.O.outer))) (m:=nf) u)))
local notation "Z₀"=> (letI : PolishSpace S₀ := W.polish; letI : MeasurableSpace S₀ := W.mS; letI : BorelSpace S₀ := W.borelS; actualSys Q Ex W.projCover gP hFin W.Fcov W.Fproper T hT hComp W.Glocal W.area z₀)
local notation "cut₀"=> (letI : PolishSpace S₀ := W.polish; letI : MeasurableSpace S₀ := W.mS; letI : BorelSpace S₀ := W.borelS; literalCut Q Ex W.projCover gP hFin W.Fcov W.Fproper T hT hComp W.Glocal W.area z₀)
local notation "useg₀"=> (letI : PolishSpace S₀ := W.polish; letI : MeasurableSpace S₀ := W.mS; letI : BorelSpace S₀ := W.borelS; useg Q W.Fcov W.Fproper W.projCover gP hComp T hT Ex)
local notation "Cthin"=>upperThin Q g₀


local notation "eqv"=> (letI : PolishSpace S₀ := W.polish; letI : MeasurableSpace S₀ := W.mS; letI : BorelSpace S₀ := W.borelS; fineEquiv Q Ex W.projCover)
local notation "hp₀" => covered (τ:=τ) O₀ hd
local instance : Finite J₀ := hFin
local notation "AE" => (letI : Finite (Isl Q g₀) := Finite.of_equiv J₀ eqv; GeneralMultibrot.ActualPrimitivePseudoUpperArch.arch Q g₀ W.projCover Ex)

/-- Both genuine repaired archives describe the same physical
closed and open fine island. The enlarged label is merely a
component-index equivalence, not a new geometric correspondence. -/
theorem actual_same_fine_open (I:J₀):(AF).intr I=(AE).intr (eqv I):=by
  change I.2.val=fineOpen Q g₀ (eqv I)
  rw [actual_isle_open_relation D₀ B₀ I (same_mark_closure Q) (same_mark_reflect Q Ex W.projCover)]
  rfl

theorem actual_same_fine_closed (I:J₀):(AF).isle I=(AE).isle (eqv I):=by
  change closure ((AF).intr I)=(AE).isle (eqv I)
  rw [actual_same_fine_open Q Ex u W I]
  exact le_antisymm (closure_minimal ((AE).sub _) ((AE).closed _)) ((AE).dense _)

theorem actual_same_exterior:(AF).S ∅=(AE).S ∅:=by
  letI : PolishSpace S₀ := W.polish
  letI : MeasurableSpace S₀ := W.mS
  letI : BorelSpace S₀ := W.borelS
  ext z
  rw [(AF).mem_S,(AE).mem_S]
  constructor
  · rintro ⟨_,h⟩
    refine ⟨trivial,?_⟩
    intro J hJ hmem
    let I:=(fineEquiv Q Ex W.projCover).symm J
    have hI:(AF).intr I=(AE).intr J:=by rw [actual_same_fine_open Q Ex u W I,(fineEquiv Q Ex W.projCover).apply_symm_apply]
    exact h I (Set.notMem_empty _) (hI.symm ▸ hmem)
  · rintro ⟨_,h⟩
    refine ⟨trivial,?_⟩
    intro I hI hmem
    exact h (eqv I) (Set.notMem_empty _) (actual_same_fine_open Q Ex u W I ▸ hmem)

/-- The actual positive collar push and the corrected arch have
the exact same exterior. This is the converse of the prior
proper-to-closed cut theorem, needed for crossing. -/
theorem actual_frame_proper_of_seq {α β:unitInterval→S₀}
    (hα:Continuous α)(hβ:Continuous β)
    (hA:∀t:J,α (toClosed t)∈Cthin)(hB:∀t:J,β (toClosed t)∈Cthin)
    (hSeq:GeneralMultibrot.RouteOrder.Seq AF α β):
    PHom (fun t:J=>⟨α (toClosed t),hA t⟩:J→Cthin)
      (fun t:J=>⟨β (toClosed t),hB t⟩:J→Cthin):=by
  obtain ⟨I,I',hHom⟩:=hSeq
  letI : Finite (Isl Q g₀) := Finite.of_equiv J₀ eqv
  obtain ⟨Push,hPc,hP0,hPin,hPpos⟩:=actual_upper_positive_push Q g₀ W.projCover Ex W.frameFin
  obtain ⟨hNo,_,_,_⟩:=actual_frame_gate_data O₀ hd C H Q.L Ex r₀ R₀
    (hr_midpoint Q) (hR_midpoint Q) Q.fineCore (actual_prepared_fine_fill Q) Q.hFr
    Q.r (fun _=>rfl) u W
  have hI:Disjoint ((AF).isle I) Cthin:=disjoint_left.2 fun z hz ht=>hNo z ht I hz
  have hI':Disjoint ((AF).isle I') Cthin:=disjoint_left.2 fun z hz ht=>hNo z ht I' hz
  exact actual_relative_hom_to_proper Push hPc hP0 hPin
    (fun s hs z hz=>hPpos s hs z (actual_same_exterior Q Ex u W ▸ hz)) hI hI' hα hβ hA hB hHom



local notation "Dk" => deck hp₀ u
local notation "Ids" => deckIsland O₀ hd u
local notation "DPr" => fun (σ:G₀) (z:S₀)=>deck_projection (P:=π₀) (x₀:=baseX) (m:=nf) hp₀ u σ z

/-- Exact deck symmetry of the actual fine physical surface. -/
def deckFineEquiv(σ:G₀):J₀≃J₀ where
  toFun:=Ids σ
  invFun:=Ids σ⁻¹
  left_inv I:=by
    refine (deck_island_mul O₀ hd u σ⁻¹ σ I).symm.trans ?_
    rw[inv_mul_cancel]
    exact deck_island_one O₀ hd u I
  right_inv I:=by
    refine (deck_island_mul O₀ hd u σ σ⁻¹ I).symm.trans ?_
    rw[mul_inv_cancel]
    exact deck_island_one O₀ hd u I

theorem actual_deck_sym(σ:G₀):
    GeneralMultibrot.RouteOrder.Sym AF (Dk σ) (deckFineEquiv Q u σ):=by
  constructor
  · intro I z
    change Dk σ z∈closure (Ids σ I).2.val↔z∈closure I.2.val
    rw[←actual_deck_fine_closed O₀ hd u σ I]
    exact (Dk σ).injective.mem_set_image
  · intro I z
    change Dk σ z∈(Ids σ I).2.val↔z∈I.2.val
    exact (Dk σ).injective.mem_set_image
  · intro z;exact Iff.rfl

/-- Literal compact cuts, transformed by the physical deck, give
exactly the deck action on the same proper upper representative. -/
theorem actual_deck_closed_class (ℓ ℓ':L₀)(k k':ℕ)(hk:1≤k)(hk':1≤k')
    (hH:(Z₀).Hits ℓ k)(hH':(Z₀).Hits ℓ' k')
    (n n':ℕ)(hn:n<(Z₀).M ℓ k)(hn':n'<(Z₀).M ℓ' k')(σ:G₀)
    (he:GeneralMultibrot.RouteOrder.Seq AF (cut₀ ℓ n) (Dk σ∘cut₀ ℓ' n')):
    useg₀ ℓ n=deckClass Q g₀ (Dk σ) (DPr σ) (useg₀ ℓ' n'):=by
  letI : PolishSpace S₀ := W.polish
  letI : MeasurableSpace S₀ := W.mS
  letI : BorelSpace S₀ := W.borelS
  have hna:=actual_hit_cut_bound Q Ex W.projCover gP hFin W.Fcov W.Fproper T hT hComp W.Glocal W.area z₀ ℓ k hk hH n hn
  have hnb:=actual_hit_cut_bound Q Ex W.projCover gP hFin W.Fcov W.Fproper T hT hComp W.Glocal W.area z₀ ℓ' k' hk' hH' n' hn'
  let R:=physicalUpperRep Q W.Fcov W.Fproper W.projCover gP hComp T hT Ex ℓ ⟨n,hna⟩
  let R':=physicalUpperRep Q W.Fcov W.Fproper W.projCover gP hComp T hT Ex ℓ' ⟨n',hnb⟩
  let S':=deckRep Q g₀ (Dk σ) (DPr σ) R'
  have hA(t:J):cut₀ ℓ n (toClosed t)= (R.path t).val:=
    actual_cut_open_eq_rep Q Ex W.projCover gP hFin W.Fcov W.Fproper T hT hComp W.Glocal W.area z₀ ℓ n hna t
  have hB(t:J):(Dk σ∘cut₀ ℓ' n') (toClosed t)=(S'.path t).val:=by
    change Dk σ (cut₀ ℓ' n' (toClosed t))=Dk σ (R'.path t).val
    exact congrArg (Dk σ) (actual_cut_open_eq_rep Q Ex W.projCover gP hFin W.Fcov W.Fproper T hT hComp W.Glocal W.area z₀ ℓ' n' hnb t)
  have hP:=actual_frame_proper_of_seq Q Ex u W
    (actual_hit_cut_geometry Q Ex W.projCover gP hFin W.Fcov W.Fproper T hT hComp W.Glocal W.area z₀ ℓ k hk hH n hn).1
    ((Dk σ).continuous.comp
      (actual_hit_cut_geometry Q Ex W.projCover gP hFin W.Fcov W.Fproper T hT hComp W.Glocal W.area z₀ ℓ' k' hk' hH' n' hn').1)
    (fun t=>(hA t).symm ▸ (R.path t).property) (fun t=>(hB t).symm ▸ (S'.path t).property) he
  rw[useg_actual_index Q Ex W.projCover gP W.Fcov W.Fproper T hT hComp ℓ ⟨n,hna⟩,
     useg_actual_index Q Ex W.projCover gP W.Fcov W.Fproper T hT hComp ℓ' ⟨n',hnb⟩]
  apply Quotient.sound
  change PHom R.path S'.path
  have eqA : (fun t:J=>⟨cut₀ ℓ n (toClosed t),(hA t).symm ▸ (R.path t).property⟩:J→Cthin)=R.path :=
    funext fun t=>Subtype.ext (hA t)
  have eqB : (fun t:J=>⟨(Dk σ∘cut₀ ℓ' n') (toClosed t),(hB t).symm ▸ (S'.path t).property⟩:J→Cthin)=S'.path :=
    funext fun t=>Subtype.ext (hB t)
  rw [eqA,eqB] at hP
  exact hP

/-- The reversed deck cut has a genuine interior end. No reversal
of the fictitious outer terminal segment is used. -/
theorem actual_reverse_deck_closed_class (ℓ ℓ':L₀)(k k':ℕ)(hk:1≤k)(hk':1≤k')
    (hH:(Z₀).Hits ℓ k)(hH':(Z₀).Hits ℓ' k')
    (n n':ℕ)(hn:n<(Z₀).M ℓ k)(hn':n'<(Z₀).M ℓ' k')(σ:G₀)
    (hInner:letI : PolishSpace S₀ := W.polish; letI : MeasurableSpace S₀ := W.mS; letI : BorelSpace S₀ := W.borelS; ∃i:ZMod p,(physicalUpperRep Q W.Fcov W.Fproper W.projCover gP hComp T hT Ex ℓ'
      ⟨n',actual_hit_cut_bound Q Ex W.projCover gP hFin W.Fcov W.Fproper T hT hComp W.Glocal W.area z₀ ℓ' k' hk' hH' n' hn'⟩).tgt=some (phase i))
    (he:GeneralMultibrot.RouteOrder.Seq AF (cut₀ ℓ n) ((Dk σ∘cut₀ ℓ' n')∘unitInterval.symm)):
    useg₀ ℓ n=reverseClass Q g₀ W.projCover gP Ex (deckClass Q g₀ (Dk σ) (DPr σ) (useg₀ ℓ' n')):=by
  letI : PolishSpace S₀ := W.polish
  letI : MeasurableSpace S₀ := W.mS
  letI : BorelSpace S₀ := W.borelS
  have hna:=actual_hit_cut_bound Q Ex W.projCover gP hFin W.Fcov W.Fproper T hT hComp W.Glocal W.area z₀ ℓ k hk hH n hn
  have hnb:=actual_hit_cut_bound Q Ex W.projCover gP hFin W.Fcov W.Fproper T hT hComp W.Glocal W.area z₀ ℓ' k' hk' hH' n' hn'
  let R:=physicalUpperRep Q W.Fcov W.Fproper W.projCover gP hComp T hT Ex ℓ ⟨n,hna⟩
  let R':=physicalUpperRep Q W.Fcov W.Fproper W.projCover gP hComp T hT Ex ℓ' ⟨n',hnb⟩
  let S':=deckRep Q g₀ (Dk σ) (DPr σ) R'
  have hA(t:J):cut₀ ℓ n (toClosed t)=(R.path t).val:=
    actual_cut_open_eq_rep Q Ex W.projCover gP hFin W.Fcov W.Fproper T hT hComp W.Glocal W.area z₀ ℓ n hna t
  have hB(t:J):((Dk σ∘cut₀ ℓ' n')∘unitInterval.symm) (toClosed t)=(S'.path (rev t)).val:=by
    change Dk σ (cut₀ ℓ' n' (unitInterval.symm (toClosed t)))=Dk σ (R'.path (rev t)).val
    rw[show unitInterval.symm (toClosed t)=toClosed (rev t) from Subtype.ext rfl]
    exact congrArg (Dk σ) (actual_cut_open_eq_rep Q Ex W.projCover gP hFin W.Fcov W.Fproper T hT hComp W.Glocal W.area z₀ ℓ' n' hnb (rev t))
  have hP:=actual_frame_proper_of_seq Q Ex u W
    (actual_hit_cut_geometry Q Ex W.projCover gP hFin W.Fcov W.Fproper T hT hComp W.Glocal W.area z₀ ℓ k hk hH n hn).1
    (((Dk σ).continuous.comp
      (actual_hit_cut_geometry Q Ex W.projCover gP hFin W.Fcov W.Fproper T hT hComp W.Glocal W.area z₀ ℓ' k' hk' hH' n' hn').1).comp unitInterval.continuous_symm)
    (fun t=>(hA t).symm ▸ (R.path t).property) (fun t=>(hB t).symm ▸ (S'.path (rev t)).property) he
  rw[useg_actual_index Q Ex W.projCover gP W.Fcov W.Fproper T hT hComp ℓ ⟨n,hna⟩,
     useg_actual_index Q Ex W.projCover gP W.Fcov W.Fproper T hT hComp ℓ' ⟨n',hnb⟩]
  apply Quotient.sound
  change PHom R.path (reverseRep Q g₀ S').path
  have hE:∃i:ZMod p,S'.tgt=some (PrimitivePhysicalCyclicScale.phase i):=hInner
  rw[reverse_rep_path,if_pos hE]
  have eqA : (fun t:J=>⟨cut₀ ℓ n (toClosed t),(hA t).symm ▸ (R.path t).property⟩:J→Cthin)=R.path :=
    funext fun t=>Subtype.ext (hA t)
  have eqB : (fun t:J=>⟨((Dk σ∘cut₀ ℓ' n')∘unitInterval.symm) (toClosed t),(hB t).symm ▸ (S'.path (rev t)).property⟩:J→Cthin)=fun t=>S'.path (rev t) :=
    funext fun t=>Subtype.ext (hB t)
  rw [eqA,eqB] at hP
  exact hP



/-- Every genuinely traversed cut in a positive marked prefix has
an inner proper target. This eliminates the apparent additional
hypothesis of the reverse-deck adapter. -/
theorem actual_cross_inner (ℓ:L₀)(k:ℕ)(hk:1≤k)(hH:(Z₀).Hits ℓ k)
    (n:ℕ)(hn:n<(Z₀).M ℓ k):
    letI : PolishSpace S₀ := W.polish; letI : MeasurableSpace S₀ := W.mS; letI : BorelSpace S₀ := W.borelS; ∃i:ZMod p,(physicalUpperRep Q W.Fcov W.Fproper W.projCover gP hComp T hT Ex ℓ
      ⟨n,actual_hit_cut_bound Q Ex W.projCover gP hFin W.Fcov W.Fproper T hT hComp W.Glocal W.area z₀ ℓ k hk hH n hn⟩).tgt=some (phase i):=by
  letI : PolishSpace S₀ := W.polish
  letI : MeasurableSpace S₀ := W.mS
  letI : BorelSpace S₀ := W.borelS
  have hN:=actual_hit_cut_bound Q Ex W.projCover gP hFin W.Fcov W.Fproper T hT hComp W.Glocal W.area z₀ ℓ k hk hH n hn
  let j:Fin ((Q.W.data.W ℓ.1).n):=⟨n,hN⟩
  obtain ⟨I,hI,_⟩:=
    ((hH.wk hk).mem_d n hn)
  have hTgt:=vertex_tgt Q Ex W.projCover gP hFin W.Fcov W.Fproper T hT hComp W.Glocal W.area z₀ ℓ n hN
  cases he:(Q.W.data.W ℓ.1).tgt j with
  | none=>
    have ht:=actual_useg_target_none Q Ex W.projCover gP W.Fcov W.Fproper T hT hComp ℓ j he
    change vertex Q Ex W.projCover gP W.Fcov W.Fproper T hT hComp ℓ (n+1)=some I at hI
    rw[hTgt,ht] at hI
    contradiction
  | some q=>
    refine ⟨ov (Q.e q),?_⟩
    rw[actual_rep_tgt Q Ex W.projCover gP W.Fcov W.Fproper T hT hComp ℓ j,he]
    rfl


/-- If two actual cut classes agree with the deck-translated class
as oriented proper arcs, their true closed target labels agree.
Use the previously proved proper-to-closed gate theorem in the
opposite direction; this avoids assuming global end-action. -/
theorem actual_same_deck_target (ℓ ℓ':L₀)(k k':ℕ)(hk:1≤k)(hk':1≤k')
    (hH:(Z₀).Hits ℓ k)(hH':(Z₀).Hits ℓ' k')
    (n n':ℕ)(hn:n<(Z₀).M ℓ k)(hn':n'<(Z₀).M ℓ' k')(σ:G₀)
    (he:useg₀ ℓ n=deckClass Q g₀ (Dk σ) (DPr σ) (useg₀ ℓ' n')):
    (Z₀).v ℓ (n+1)=((Z₀).v ℓ' (n'+1)).map (deckFineEquiv Q u σ):=by
  letI : PolishSpace S₀ := W.polish
  letI : MeasurableSpace S₀ := W.mS
  letI : BorelSpace S₀ := W.borelS
  have hna:=actual_hit_cut_bound Q Ex W.projCover gP hFin W.Fcov W.Fproper T hT hComp W.Glocal W.area z₀ ℓ k hk hH n hn
  have hnb:=actual_hit_cut_bound Q Ex W.projCover gP hFin W.Fcov W.Fproper T hT hComp W.Glocal W.area z₀ ℓ' k' hk' hH' n' hn'
  let R:=physicalUpperRep Q W.Fcov W.Fproper W.projCover gP hComp T hT Ex ℓ ⟨n,hna⟩
  let R':=physicalUpperRep Q W.Fcov W.Fproper W.projCover gP hComp T hT Ex ℓ' ⟨n',hnb⟩
  let S':=deckRep Q g₀ (Dk σ) (DPr σ) R'
  have hP:PHom R.path S'.path:=by
    rw[useg_actual_index Q Ex W.projCover gP W.Fcov W.Fproper T hT hComp ℓ ⟨n,hna⟩,
       useg_actual_index Q Ex W.projCover gP W.Fcov W.Fproper T hT hComp ℓ' ⟨n',hnb⟩] at he
    exact Quotient.exact he
  have hA(t:J):cut₀ ℓ n (closeParam t)=(R.path t).val:=
    actual_cut_open_eq_rep Q Ex W.projCover gP hFin W.Fcov W.Fproper T hT hComp W.Glocal W.area z₀ ℓ n hna t
  have hB(t:J):(Dk σ∘cut₀ ℓ' n') (closeParam t)=(S'.path t).val:=by
    change Dk σ (cut₀ ℓ' n' (closeParam t))=Dk σ (R'.path t).val
    exact congrArg (Dk σ) (actual_cut_open_eq_rep Q Ex W.projCover gP hFin W.Fcov W.Fproper T hT hComp W.Glocal W.area z₀ ℓ' n' hnb t)
  let α:=cut₀ ℓ n
  let β:=Dk σ∘cut₀ ℓ' n'
  obtain ⟨hc,hV,⟨I,h0⟩,⟨_,_⟩⟩:=actual_hit_cut_geometry Q Ex W.projCover gP hFin W.Fcov W.Fproper T hT hComp W.Glocal W.area z₀ ℓ k hk hH n hn
  obtain ⟨hc',hV',_,_⟩:=actual_hit_cut_geometry Q Ex W.projCover gP hFin W.Fcov W.Fproper T hT hComp W.Glocal W.area z₀ ℓ' k' hk' hH' n' hn'
  obtain ⟨I₁,hI₁,h1⟩:=(hH.wk hk).mem_d n hn
  obtain ⟨J₁,hJ₁,h1'⟩:=(hH'.wk hk').mem_d n' hn'
  have ha1:α 1∈(AF).isle I₁:=by simpa [α,literalCut] using h1
  have hb1:β 1∈(AF).isle (Ids σ J₁):=((actual_deck_sym Q Ex u W σ).isle J₁ _).2
    (by simpa [literalCut] using h1')
  have hβV:∀t,β t∈(AF).S ∅:=by
    intro t
    have h:=mem_image_of_mem (Dk σ) (hV' t)
    rw[(actual_deck_sym Q Ex u W σ).image_S,Set.image_empty] at h
    exact h
  obtain ⟨hB0,hB1⟩:=actual_hit_cut_end_not_thin Q Ex W.projCover gP hFin W.Fcov W.Fproper T hT hComp W.Glocal W.area z₀ ℓ' k' hk' hH' n' hn'
  have hβ0:β 0∉Cthin:=by
    intro ht
    apply hB0
    change physicalG g₀ (Dk σ (cut₀ ℓ' n' 0))∈trimmed H Q.L Q.r at ht
    change physicalG g₀ (cut₀ ℓ' n' 0)∈trimmed H Q.L Q.r
    have hproj : physicalG g₀ (Dk σ (cut₀ ℓ' n' 0)) = physicalG g₀ (cut₀ ℓ' n' 0) :=
      congrArg (fun z : X₀ => z.val) (DPr σ (cut₀ ℓ' n' 0))
    rwa [hproj] at ht
  have hβ1:β 1∉Cthin:=by
    intro ht
    apply hB1
    change physicalG g₀ (Dk σ (cut₀ ℓ' n' 1))∈trimmed H Q.L Q.r at ht
    change physicalG g₀ (cut₀ ℓ' n' 1)∈trimmed H Q.L Q.r
    have hproj : physicalG g₀ (Dk σ (cut₀ ℓ' n' 1)) = physicalG g₀ (cut₀ ℓ' n' 1) :=
      congrArg (fun z : X₀ => z.val) (DPr σ (cut₀ ℓ' n' 1))
    rwa [hproj] at ht
  have hαW(t:J):α (closeParam t)∈Cthin:=by unfold α; rw[hA]; exact (R.path t).property
  have hβW(t:J):β (closeParam t)∈Cthin:=by unfold β; rw[hB]; exact (S'.path t).property
  have hSame:PHom (fun t:J=>⟨α (closeParam t),hαW t⟩:J→Cthin)
      (fun t:J=>⟨β (closeParam t),hβW t⟩:J→Cthin):=by
    rw[show (fun t:J=>⟨α (closeParam t),hαW t⟩:J→Cthin)=R.path from funext fun t=>Subtype.ext (hA t),
      show (fun t:J=>⟨β (closeParam t),hβW t⟩:J→Cthin)=S'.path from funext fun t=>Subtype.ext (hB t)]
    exact hP
  have hArch:AF=AC:=fineArch_eq_actualFrameArch Q Ex u W
  have hSeq:GeneralMultibrot.RouteOrder.Seq AF α β:=by
    rw[hArch] at hV hβV h0 ha1 ⊢
    exact actual_frame_seq_of_proper O₀ hd C H Q.L Ex r₀ R₀ (hr_midpoint Q) (hR_midpoint Q)
      Q.fineCore (actual_prepared_fine_fill Q) Q.hFr Q.r (fun _=>rfl) u W α β hc
      ((Dk σ).continuous.comp hc') hV hβV hαW hβW I I₁ h0 ha1 hβ0 hβ1 hSame
  obtain ⟨_,M,hHom⟩:=hSeq
  have hE:I₁=Ids σ J₁:=((AF).disj _ _ _ ha1 (GeneralMultibrot.RouteOrder.Sys.Hom.ends hHom).1.2).trans
    ((AF).disj _ _ _ (GeneralMultibrot.RouteOrder.Sys.Hom.ends hHom).2.2 hb1)
  rw[hI₁,hJ₁,Option.map_some]
  exact congrArg some hE

local notation "BR" => frameRim Q Ex u W

/-- Actual crossing core, with the two orientation alternatives
as literal proper upper quotient equalities on the same flow.
Oriented trace follows by the exact closed target argument above. -/
theorem actual_crossing_core(σ:G₀){k:ℕ}(hk:1≤k)
    {f g₁ g₂ f' g₁' g₂':L₀}
    (hp:∀j,1≤j→j≤k→(Z₀).pcls BR j g₁=(Z₀).pcls BR j f∧(Z₀).pcls BR j g₂=(Z₀).pcls BR j f)
    (hl:(Z₀).lcls BR k g₁=(Z₀).lcls BR k f∧(Z₀).lcls BR k g₂=(Z₀).lcls BR k f)
    (hp':∀j,1≤j→j≤k→(Z₀).pcls BR j g₁'=(Z₀).pcls BR j f'∧(Z₀).pcls BR j g₂'=(Z₀).pcls BR j f')
    (hl':(Z₀).lcls BR k g₁'=(Z₀).lcls BR k f'∧(Z₀).lcls BR k g₂'=(Z₀).lcls BR k f')
    (h1:(Z₀).coord BR g₁<(Z₀).coord BR f)(h2:(Z₀).coord BR f<(Z₀).coord BR g₂)
    (h1':(Z₀).coord BR g₁'<(Z₀).coord BR f')(h2':(Z₀).coord BR f'<(Z₀).coord BR g₂')
    (hd:∀g∈({g₁,g₂}:Set L₀),∀g'∈({g₁',g₂'}:Set L₀),∀y∈(Z₀).dom g,∀y'∈(Z₀).dom g',(Z₀).γ g y≠Dk σ ((Z₀).γ g' y'))
    (hm:∃y∈Ioo ((Z₀).c f ((Z₀).M f k-1)) ((Z₀).d f ((Z₀).M f k-1)),∃y'∈Ioo ((Z₀).c f' ((Z₀).M f' k-1)) ((Z₀).d f' ((Z₀).M f' k-1)),
      (Z₀).γ f y=Dk σ ((Z₀).γ f' y')):
    let a:=useg₀ f ((Z₀).M f k-1)
    let b:=deckClass Q g₀ (Dk σ) (DPr σ) (useg₀ f' ((Z₀).M f' k-1))
    (a=b∨a=reverseClass Q g₀ W.projCover gP Ex b)∧
    (a=b→
      (∃g'∈({g₁',g₂'}:Set L₀),Trace (fun n=>((Z₀).v g' n).map (deckFineEquiv Q u σ)) ((Z₀).v g₁ 0)
        (fun j=>(Z₀).v g₁ ((Z₀).M g₁ j)) k)∨
      ∃g∈({g₁,g₂}:Set L₀),Trace ((Z₀).v g) (((Z₀).v g₁' 0).map (deckFineEquiv Q u σ))
        (fun j=>((Z₀).v g₁' ((Z₀).M g₁' j)).map (deckFineEquiv Q u σ)) k):=by
  letI : PolishSpace S₀ := W.polish
  letI : MeasurableSpace S₀ := W.mS
  letI : BorelSpace S₀ := W.borelS
  have hFl:=route_flanks_of_classes Z₀ BR hk hp hl h1 h2
  have hFl':=route_flanks_of_classes Z₀ BR hk hp' hl' h1' h2'
  have hH:(Z₀).Hits f k:=hFl.2.1.2.1
  have hH':(Z₀).Hits f' k:=hFl'.2.1.2.1
  obtain ⟨hCross,hTrace⟩:=RouteOrder.Sys.crossing (Z:=Z₀) (B:=BR) rectFact_checked
    (actual_frame_planeCov Q u W) (actual_deck_sym Q Ex u W σ) hk hFl hFl' hd hm
  have hPos:0<(Z₀).M f k:=hit_pos hk hH.ex
  have hPos':0<(Z₀).M f' k:=hit_pos hk hH'.ex
  have hn:(Z₀).M f k-1<(Z₀).M f k:=by omega
  have hn':(Z₀).M f' k-1<(Z₀).M f' k:=by omega
  refine ⟨?_,?_⟩
  · rcases hCross with h|h
    · exact Or.inl (actual_deck_closed_class Q Ex u W T hT z₀ f f' k k hk hk hH hH' _ _ hn hn' σ h)
    · exact Or.inr (actual_reverse_deck_closed_class Q Ex u W T hT z₀ f f' k k hk hk hH hH' _ _ hn hn' σ
      (actual_cross_inner Q Ex u W T hT z₀ f' k hk hH' _ hn') h)
  · intro he
    apply hTrace
    have h:=actual_same_deck_target Q Ex u W T hT z₀ f f' k k hk hk hH hH' _ _ hn hn' σ he
    rw[show (Z₀).M f k-1+1=(Z₀).M f k by omega,
      show (Z₀).M f' k-1+1=(Z₀).M f' k by omega] at h
    exact h

end GeneralMultibrot.ActualPrimitivePseudoCoverCrossing
