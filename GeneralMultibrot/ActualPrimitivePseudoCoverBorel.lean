/- Source-only actual corrected primitive Pas. The actual same-frame
   proper-to-closed theorem consumes literal cuts and their existing
   proper homotopy, after exact frame-arch identification. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoRimPush
public import GeneralMultibrot.ActualPrimitivePseudoCoverTopo
public import GeneralMultibrot.PrimitiveActualRimCoordinate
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
open GeneralMultibrot.PrimitiveActualRimCoordinate
open GeneralMultibrot.ActualPrimitivePseudoFramePas GeneralMultibrot.ActualPrimitivePseudoCoverTopo
open GeneralMultibrot.RouteFirstHits GeneralMultibrot.RouteOrder
open GeneralMultibrot.ActualPrimitivePseudoBaseMonodromy (ov)
namespace GeneralMultibrot.ActualPrimitivePseudoCoverBorel
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 550000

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
variable {f:ℕ}(u:Fin (f+1)≃↥(Sheet (τ:=τ) (Q.O.outer)))
local notation "S₀"=>↥(Regular (P:=π₀) (x₀:=baseX) (m:=f) u)
local notation "g₀"=>projection (P:=π₀) (x₀:=baseX) (m:=f) u
local notation "f₀"=>factor (P:=π₀) (x₀:=baseX) (m:=f) u
local notation "e₀"=>factDegree O₀ hd u
local notation "J₀"=>Island (G:=g₀) D₀
local notation "L₀"=>Q.W.data.Leaf×Fin e₀
variable (W:FrameData (Q.O.outer) hd u)
local instance : LocallyPathConnectedSpace X₀:=(targetOpen (τ:=τ) O₀).locallyPathConnectedSpace
local notation "gP"=>actual_frame_projection_proper O₀ hd u W
local notation "hFin"=>islands_fin (τ:=τ) O₀ hd u
local notation "hComp"=>fun z:S₀=>projection_factor (P:=π₀) (x₀:=baseX) (m:=f) u z
local notation "AF"=>fineArch Q Ex W.projCover hFin
local notation "AC"=>actualArch O₀ hd C H Q.L Ex r₀ R₀ (hr_midpoint Q) (hR_midpoint Q)
  Q.fineCore (actual_prepared_fine_fill Q) Q.hFr u W
variable (T:ℕ→Chart (factor (P:=(π (τ:=τ) (Q.O.outer))) (x₀:=(commonPoint (τ:=τ) (Q.O.outer))) (m:=f) u) (factDegree (Q.O.outer) hd u))(hT:∀z:(GeneralMultibrot.ActualPrimitivePseudoMarkedCover.E (τ:=τ) (Q.O.outer)),∃k,z∈(T k).U)(z₀:(↥(Regular (P:=(π (τ:=τ) (Q.O.outer))) (x₀:=(commonPoint (τ:=τ) (Q.O.outer))) (m:=f) u)))
local notation "Z₀"=> (letI : PolishSpace S₀ := W.polish; letI : MeasurableSpace S₀ := W.mS; letI : BorelSpace S₀ := W.borelS; actualSys Q Ex W.projCover gP hFin W.Fcov W.Fproper T hT hComp W.Glocal W.area z₀)
local notation "cut₀"=> (letI : PolishSpace S₀ := W.polish; letI : MeasurableSpace S₀ := W.mS; letI : BorelSpace S₀ := W.borelS; literalCut Q Ex W.projCover gP hFin W.Fcov W.Fproper T hT hComp W.Glocal W.area z₀)
local notation "useg₀"=> (letI : PolishSpace S₀ := W.polish; letI : MeasurableSpace S₀ := W.mS; letI : BorelSpace S₀ := W.borelS; useg Q W.Fcov W.Fproper W.projCover gP hComp T hT Ex)
local notation "Cthin"=>upperThin Q g₀



local instance : StandardBorelSpace Q.W.data.Leaf:=Q.W.borel
local instance : Finite J₀:=hFin
local notation "BR" => frameRim Q Ex u W
local instance : ∀I:J₀,Finite ((BR).Cir I):=frame_rim_finite Q Ex u W

/-- Actual geometric input still to be supplied by the corrected
raw-contact ordinal reconstruction. No assumption on Borel homotopy
classes or on any measure or density is made here. Invalid indices
need not agree with the arbitrary fallbacks in the physical Sys. -/
structure ActualReadout where
  len_meas:Measurable (Z₀).len
  start_meas:letI : PolishSpace S₀ := W.polish; letI : MeasurableSpace S₀ := W.mS; letI : BorelSpace S₀ := W.borelS; Measurable (Z₀).st
  vread:ℕ→L₀→Option J₀
  vmeas:∀n,MeasurableSet {ℓ|vread n ℓ=none}
  vmeas_some:∀n I,MeasurableSet {ℓ|vread n ℓ=some I}
  exactV:∀ℓ n,n≤(Z₀).len ℓ→vread n ℓ=(Z₀).v ℓ n

variable (R:ActualReadout Q Ex u W T hT z₀)
def countRead (n:ℕ)(ℓ:L₀):ℕ:=#(met (fun k=>R.vread k ℓ) n)
theorem actual_count_read_meas(n:ℕ):Measurable (countRead Q Ex u W T hT z₀ R n):=by
  letI:Fintype J₀:=Fintype.ofFinite _
  have he:countRead Q Ex u W T hT z₀ R n=fun ℓ=>∑I:J₀,if ∃k≤n,R.vread k ℓ=some I then (1:ℕ) else 0:=by
    funext ℓ
    have hSet:met (fun k=>R.vread k ℓ) n=Finset.univ.filter (fun I=>∃k≤n,R.vread k ℓ=some I):=by
      apply Finset.ext
      intro I
      rw [mem_met,Finset.mem_filter]
      exact ⟨fun h=>⟨Finset.mem_univ _,h⟩,fun h=>h.2⟩
    rw[countRead,hSet,Finset.card_filter]
  rw[he]
  refine Finset.measurable_sum _ fun I _=>measurable_const.ite ?_ measurable_const
  have he':{ℓ:L₀|∃k≤n,R.vread k ℓ=some I}=⋃k:Fin (n+1),{ℓ:L₀|R.vread k.val ℓ=some I}:=by
    ext ℓ;constructor
    · rintro ⟨k,hk,h⟩;exact mem_iUnion.2 ⟨⟨k,by omega⟩,h⟩
    · intro h;obtain ⟨k,hk⟩:=mem_iUnion.1 h
      exact ⟨k,by have:=k.isLt;omega,hk⟩
  rw[he']
  exact MeasurableSet.iUnion fun k=>R.vmeas_some k.val I

theorem count_read_eq(ℓ:L₀)(n:ℕ)(hn:n≤(Z₀).len ℓ):
    countRead Q Ex u W T hT z₀ R n ℓ=#(met ((Z₀).v ℓ) n):=by
  unfold countRead
  congr 1
  ext I
  rw [mem_met,mem_met]
  constructor <;> rintro ⟨k,hk,hI⟩
  · exact ⟨k,hk,(R.exactV ℓ k (hk.trans hn)).symm.trans hI⟩
  · exact ⟨k,hk,(R.exactV ℓ k (hk.trans hn)).trans hI⟩

include R
/-- Read the exact positive hit on the real finite physical prefix.
Each fibre is a finite first-hit test plus validity, all Borel. -/
theorem actual_hit_fiber_meas(j n:ℕ):
    MeasurableSet {ℓ:L₀|(Z₀).Hits ℓ j∧(Z₀).M ℓ j=n}:=by
  let Cn:=countRead Q Ex u W T hT z₀ R
  have he:{ℓ:L₀|(Z₀).Hits ℓ j∧(Z₀).M ℓ j=n}=
    {ℓ:L₀|n≤(Z₀).len ℓ}∩{ℓ:L₀|j+1≤Cn n ℓ}∩⋂k<n,{ℓ:L₀|Cn k ℓ≤j}:=by
    ext ℓ
    simp only[Cn,mem_setOf_eq,mem_inter_iff,mem_iInter]
    constructor
    · rintro ⟨hH,hEq⟩
      obtain ⟨k,hk,hCount⟩:=hH
      have hn:n≤(Z₀).len ℓ:=hEq ▸ (hit_le hCount).trans hk
      refine ⟨⟨hn,?_⟩,?_⟩
      · rw[count_read_eq Q Ex u W T hT z₀ R ℓ n hn,←hEq]
        exact le_card_hit ⟨k,hCount⟩
      · intro k' hk'
        rw[count_read_eq Q Ex u W T hT z₀ R ℓ k' (hk'.le.trans hn)]
        exact lt_of_lt_hit (v:=(Z₀).v ℓ) (k:=j) (show k'<(Z₀).M ℓ j by rwa[hEq])
    · rintro ⟨⟨hn,hN⟩,hPrev⟩
      rw[count_read_eq Q Ex u W T hT z₀ R ℓ n hn] at hN
      refine ⟨⟨n,hn,hN⟩,?_⟩
      have hle:(Z₀).M ℓ j≤n:=hit_le hN
      by_contra hne
      have hlt:=lt_of_le_of_ne hle hne
      have hC:=hPrev _ hlt
      rw[count_read_eq Q Ex u W T hT z₀ R ℓ _ (hlt.le.trans hn)] at hC
      have he:=le_card_hit (v:=(Z₀).v ℓ) (k:=j) ⟨n,hN⟩
      exact Nat.not_succ_le_self j (he.trans hC)
  rw[he]
  exact ((measurableSet_le measurable_const R.len_meas).inter
    (measurableSet_le measurable_const (actual_count_read_meas Q Ex u W T hT z₀ R n))).inter
    (MeasurableSet.iInter fun k=>MeasurableSet.iInter fun _=>measurableSet_le
      (actual_count_read_meas Q Ex u W T hT z₀ R k) measurable_const)

theorem actual_hit_label_meas(j:ℕ)(I:Option J₀):
    MeasurableSet {ℓ:L₀|(Z₀).Hits ℓ j∧(Z₀).v ℓ ((Z₀).M ℓ j)=I}:=by
  have he:{ℓ:L₀|(Z₀).Hits ℓ j∧(Z₀).v ℓ ((Z₀).M ℓ j)=I}=
    ⋃n:ℕ,{ℓ:L₀|(Z₀).Hits ℓ j∧(Z₀).M ℓ j=n}∩{ℓ:L₀|R.vread n ℓ=I}:=by
    ext ℓ;constructor
    · rintro ⟨hH,hI⟩
      obtain ⟨k,hk,hN⟩:=id hH
      have hM:(Z₀).M ℓ j≤(Z₀).len ℓ:=(hit_le hN).trans hk
      exact mem_iUnion.2 ⟨(Z₀).M ℓ j,⟨hH,rfl⟩,(R.exactV ℓ _ hM).trans hI⟩
    · intro h
      obtain ⟨n,⟨hH,hEq⟩,hI⟩:=mem_iUnion.1 h
      obtain ⟨k,hk,hN⟩:=id hH
      have hn:n≤(Z₀).len ℓ:=hEq ▸ (hit_le hN).trans hk
      refine ⟨hH,?_⟩
      rw[hEq]
      exact (R.exactV ℓ n hn).symm.trans hI
  rw[he]
  apply MeasurableSet.iUnion
  intro n
  apply (actual_hit_fiber_meas Q Ex u W T hT z₀ R j n).inter
  cases I with
  | none=>exact R.vmeas n
  | some I=>exact R.vmeas_some n I

theorem actual_coord_meas:Measurable ((Z₀).coord BR):=
  by
    letI : PolishSpace S₀ := W.polish
    letI : MeasurableSpace S₀ := W.mS
    letI : BorelSpace S₀ := W.borelS
    exact actual_rim_coordinate_measurable BR Z₀ R.start_meas

/-- Exact relative proper-class label fibres on a Borel stratum of
the physical lengths and vertices; topological interval theorem
supplies the Borel classes, rather than postulating them. -/
theorem actual_class_bundle (S:Set L₀)(hS:MeasurableSet S)(k:ℕ)(hk:1≤k)
    (hH:∀ℓ∈S,(Z₀).Hits ℓ k)(I₀:Option J₀)(h:Fin k→Option J₀)(c c':Fin k→Set L₀):
    MeasurableSet {ℓ:L₀|ℓ∈S∧(Z₀).v ℓ 0=I₀∧
      ∀j:Fin k,(Z₀).v ℓ ((Z₀).M ℓ (j+1))=h j∧(Z₀).pcls BR (j+1) ℓ=c j∧(Z₀).lcls BR (j+1) ℓ=c' j}:=by
  letI : PolishSpace S₀ := W.polish
  letI : MeasurableSpace S₀ := W.mS
  letI : BorelSpace S₀ := W.borelS
  let S':Set L₀:={ℓ|ℓ∈S∧(Z₀).v ℓ 0=I₀∧∀j:Fin k,(Z₀).v ℓ ((Z₀).M ℓ (j+1))=h j}
  have hS':MeasurableSet S':=by
    have he:S'=S∩{ℓ|R.vread 0 ℓ=I₀}∩⋂j:Fin k,{ℓ|(Z₀).Hits ℓ (j+1)∧(Z₀).v ℓ ((Z₀).M ℓ (j+1))=h j}:=by
      ext ℓ
      simp only[S',mem_setOf_eq,mem_inter_iff,mem_iInter]
      rw[R.exactV ℓ 0 (Nat.zero_le _)]
      constructor
      · rintro ⟨hℓ,h0,hJ⟩
        exact ⟨⟨hℓ,h0⟩,fun j=>⟨(hH ℓ hℓ).mono (by omega),hJ j⟩⟩
      · rintro ⟨⟨hℓ,h0⟩,hJ⟩
        exact ⟨hℓ,h0,fun j=>(hJ j).2⟩
    rw[he]
    refine (hS.inter ?_).inter (MeasurableSet.iInter fun j=>actual_hit_label_meas Q Ex u W T hT z₀ R (j+1) (h j))
    cases I₀ with
    | none=>exact R.vmeas 0
    | some I=>exact R.vmeas_some 0 I
  have hv:∀ℓ∈S',∀ℓ'∈S',∀j,1≤j→j≤k→(Z₀).v ℓ ((Z₀).M ℓ j)=(Z₀).v ℓ' ((Z₀).M ℓ' j):=by
    intro ℓ hℓ ℓ' hℓ' j hj hjk
    let i:Fin k:=⟨j-1,by omega⟩
    simpa only[i,Nat.sub_add_cancel hj] using (hℓ.2.2 i).trans (hℓ'.2.2 i).symm
  have hC:=RouteOrder.Sys.meas_cls (Z:=Z₀) (B:=BR) rectFact_checked
    (actual_frame_planeCov Q u W) (actual_coord_meas Q Ex u W T hT z₀ R)
    (actual_rim_start_circle_measurable BR Z₀ R.start_meas)
    (fun ℓ I h=>actual_start_not_intr Q Ex W.projCover gP hFin W.Fcov W.Fproper T hT hComp W.Glocal W.area z₀ ℓ 1 le_rfl h I)
    hk hS' (fun ℓ hℓ=>hH ℓ hℓ.1) hv c c'
  convert hC using 1
  ext ℓ
  exact ⟨fun hℓ=>⟨⟨hℓ.1,hℓ.2.1,fun j=>(hℓ.2.2 j).1⟩,fun j=>(hℓ.2.2 j).2⟩,
    fun hℓ=>⟨hℓ.1.1,hℓ.1.2.1,fun j=>⟨hℓ.1.2.2 j,hℓ.2 j⟩⟩⟩



variable {Dmax:ℕ}(hD:d^τ≤Dmax)
local notation "BB"=>PseudoPrepared.base hd C H D A b hneq Q hD
local notation "src₀"=> (letI : PolishSpace S₀ := W.polish; letI : MeasurableSpace S₀ := W.mS; letI : BorelSpace S₀ := W.borelS; fineSource Q Ex W.projCover gP)
local notation "tgt₀"=> (letI : PolishSpace S₀ := W.polish; letI : MeasurableSpace S₀ := W.mS; letI : BorelSpace S₀ := W.borelS; fineTarget Q Ex W.projCover gP)
local notation "rawVis"=> (fun ℓ:L₀=>vis src₀ tgt₀ (useg₀ ℓ))

/-- The exact literal Cover.meas_label is reduced to the
corrected Base.Long Borel property and finite vertex readouts.
No equality is used beyond the actual finite retained length. -/
theorem actual_cover_meas_label(k:ℕ)(hk:1≤k)(a:ℕ→ℝ)
    (hLong:MeasurableSet ((BB).Long k a))(I₀:Option J₀)(h:Fin k→Option J₀)(c c':Fin k→Set L₀):
    MeasurableSet {ℓ:L₀|ℓ.1∈(BB).Long k a∧rawVis ℓ 0=I₀∧
      ∀j:Fin k,rawVis ℓ (hit (rawVis ℓ) (j+1))=h j∧(Z₀).pcls BR (j+1) ℓ=c j∧(Z₀).lcls BR (j+1) ℓ=c' j}:=by
  let S:Set L₀:={ℓ|ℓ.1∈(BB).Long k a}
  have hH(ℓ:L₀)(hℓ:ℓ∈S):(Z₀).Hits ℓ k:=actual_long_hits Q Ex u W T hT z₀ hD k a ℓ hℓ
  have hBack(ℓ:L₀)(hℓ:ℓ∈S)(j:Fin k):
      rawVis ℓ (hit (rawVis ℓ) (j+1))=(Z₀).v ℓ ((Z₀).M ℓ (j+1)):=by
    have hH':(Z₀).Hits ℓ (j+1):=(hH ℓ hℓ).mono (by omega)
    obtain ⟨n,hn,hN⟩:=id hH'
    have hM:(Z₀).M ℓ (j+1)≤(Z₀).len ℓ:=(hit_le hN).trans hn
    rw[actual_hit_eq_vis Q Ex u W T hT z₀ ℓ (j+1) hH']
    exact rawVis_vertex_eq Q Ex u W T hT z₀ ℓ _ hM
  have hC:=actual_class_bundle Q Ex u W T hT z₀ R S (hLong.preimage measurable_fst) k hk hH I₀ h c c'
  convert hC using 1
  ext ℓ
  by_cases hℓ:ℓ∈S
  · simp only[mem_setOf_eq]
    simp only[rawVis_vertex_eq Q Ex u W T hT z₀ ℓ 0 (Nat.zero_le _),hBack ℓ hℓ]
    <;> rfl
  · simp [S] at hℓ
    simp [S,hℓ]

/-- Actual terminal domain bundle, conditional only on measurable
literal corrected Base.Long and the fixed-index physical piece
bundles. First-hit selection itself is the theorem above. -/
theorem actual_cover_meas_term(m:ℕ)(a:ℕ→ℝ)(k:ℕ)(hk:1≤k)(hkm:k≤m)
    (hLong:MeasurableSet ((BB).Long m a))
    (hPiece:∀n,MeasurableSet {z:(BB).Leaf×ℝ|z.2∈(BB).piece z.1 n}):
    MeasurableSet {z:L₀×ℝ|z.1.1∈(BB).Long m a∧
      z.2∈(BB).piece z.1.1 (hit (rawVis z.1) k-1)}:=by
  have he:{z:L₀×ℝ|z.1.1∈(BB).Long m a∧
      z.2∈(BB).piece z.1.1 (hit (rawVis z.1) k-1)}=
    ((Prod.fst∘Prod.fst)⁻¹' (BB).Long m a)∩
    ⋃n:ℕ,(Prod.fst⁻¹'{ℓ:L₀|(Z₀).Hits ℓ k∧(Z₀).M ℓ k=n})∩
      {z:L₀×ℝ|z.2∈(BB).piece z.1.1 (n-1)}:=by
    ext z
    constructor
    · rintro ⟨hL,hP⟩
      have hH:(Z₀).Hits z.1 k:=(actual_long_hits Q Ex u W T hT z₀ hD m a z.1 hL).mono hkm
      exact ⟨hL,mem_iUnion.2 ⟨(Z₀).M z.1 k,⟨hH,rfl⟩,by
        simp only[actual_hit_eq_vis Q Ex u W T hT z₀ z.1 k hH] at hP
        exact hP⟩⟩
    · rintro ⟨hL,hN⟩
      obtain ⟨n,⟨hH,hEq⟩,hP⟩:=mem_iUnion.1 hN
      exact ⟨hL,by rwa[actual_hit_eq_vis Q Ex u W T hT z₀ z.1 k hH,hEq]⟩
  rw[he]
  exact (hLong.preimage (measurable_fst.comp measurable_fst)).inter
    (MeasurableSet.iUnion fun n=>((actual_hit_fiber_meas Q Ex u W T hT z₀ R k n).preimage measurable_fst).inter
      ((hPiece (n-1)).preimage ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))

end GeneralMultibrot.ActualPrimitivePseudoCoverBorel
