/- Source-only actual corrected primitive Pas. The actual same-frame
   proper-to-closed theorem consumes literal cuts and their existing
   proper homotopy, after exact frame-arch identification. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoRimPush
public import GeneralMultibrot.ActualPrimitivePseudoCoverBorel
public import GeneralMultibrot.ActualPrimitivePseudoBorelLong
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
open GeneralMultibrot.ActualPrimitivePseudoBorelLong GeneralMultibrot.ActualPrimitivePseudoBorelWalkFields
open GeneralMultibrot.ActualPrimitivePseudoCoverBorel GeneralMultibrot.ActualPrimitivePseudoMeasuredFrameFields
open GeneralMultibrot.ActualPrimitivePseudoFlowRetainedGapPasPass
open GeneralMultibrot.ActualPrimitivePseudoBaseMonodromy (ov)
namespace GeneralMultibrot.ActualPrimitivePseudoCoverActualReadout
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
local notation "W₀"=>Q.W.data.W
local notation "V"=>coverFlow Q u W T hT z₀

/-- The exact corrected physical number of retained gaps is Borel,
since its lower threshold tests are the corrected ordinal tests. -/
theorem actual_length_meas:Measurable (fun ℓ:Q.W.data.Leaf=>(W₀ ℓ).n):=by
  apply measurable_to_countable'
  intro n
  have he:{ℓ:Q.W.data.Leaf|(W₀ ℓ).n=n}=
      {ℓ:Q.W.data.Leaf|n≤(W₀ ℓ).n}\{ℓ:Q.W.data.Leaf|n+1≤(W₀ ℓ).n}:=by
    ext ℓ
    simp only[mem_setOf_eq,mem_diff]
    omega
  change MeasurableSet {ℓ:Q.W.data.Leaf|(W₀ ℓ).n=n}
  rw[he]
  exact (actual_le_length_meas Q n).diff (actual_le_length_meas Q (n+1))

/-- Actual measured point evaluation at any Borel height readout.
No arbitrary sample path is introduced. -/
def evalAt (h:Q.W.data.Leaf→ℝ)(ℓ:L₀):S₀:=letI : PolishSpace S₀ := W.polish; letI : MeasurableSpace S₀ := W.mS; letI : BorelSpace S₀ := W.borelS; (V).pos (ℓ,h ℓ.1)

theorem eval_at_meas (h:Q.W.data.Leaf→ℝ)(hh:Measurable h):
    letI : PolishSpace S₀ := W.polish; letI : MeasurableSpace S₀ := W.mS; letI : BorelSpace S₀ := W.borelS; Measurable (evalAt Q u W T hT z₀ h):=
  letI : PolishSpace S₀ := W.polish; letI : MeasurableSpace S₀ := W.mS; letI : BorelSpace S₀ := W.borelS; (V).pos_meas.comp (measurable_id.prodMk (hh.comp measurable_fst))

theorem actual_start_read_meas:letI : PolishSpace S₀ := W.polish; letI : MeasurableSpace S₀ := W.mS; letI : BorelSpace S₀ := W.borelS; Measurable (Z₀).st:=by
  letI : PolishSpace S₀ := W.polish
  letI : MeasurableSpace S₀ := W.mS
  letI : BorelSpace S₀ := W.borelS
  have he:(Z₀).st=evalAt Q u W T hT z₀ (leftRead Q 0):=by
    funext ℓ
    change (Z₀).γ ℓ (c₀ Q ℓ 0)=(V).pos (ℓ,leftRead Q 0 ℓ.1)
    have h0:0<(W₀ ℓ.1).n:=(W₀ ℓ.1).pos
    rw[c₀_eq Q ℓ 0 h0,(actual_field_eq Q ℓ.1 ⟨0,h0⟩).1]
    rfl
  rw[he]
  exact eval_at_meas Q u W T hT z₀ _ (left_read_meas Q 0)

/-- Actual closed fine-component label, defined without class choice
beyond the unique point-containing component. -/
def pointFine (x:S₀):Option J₀:=
  if h:∃I:J₀,x∈(AF).isle I then some h.choose else none

theorem point_fine_some (x:S₀)(I:J₀):pointFine Q Ex u W x=some I↔x∈(AF).isle I:=by
  unfold pointFine
  by_cases h:∃I:J₀,x∈(AF).isle I
  · rw[dif_pos h]
    constructor
    · intro he
      exact Option.some.inj he ▸ h.choose_spec
    · intro hI
      exact congrArg some ((AF).disj _ _ _ h.choose_spec hI)
  · rw[dif_neg h]
    exact ⟨fun he=>False.elim (Option.some_ne_none I he.symm),fun hi=>False.elim (h ⟨I,hi⟩)⟩

/-- Read a fine vertex from the exact measured point, with the
actual outer end explicitly marked none. In particular arbitrary
flow fallback at the outer boundary is never used to label a vertex. -/
def upperRead:ℕ→L₀→Option J₀
  | 0=>fun ℓ=>pointFine Q Ex u W (evalAt Q u W T hT z₀ (leftRead Q 0) ℓ)
  | n+1=>fun ℓ=>if finishRead Q n ℓ.1=none then none
      else pointFine Q Ex u W (evalAt Q u W T hT z₀ (rightRead Q n) ℓ)

theorem upper_read_some_meas(n:ℕ)(I:J₀):
    MeasurableSet {ℓ:L₀|upperRead Q Ex u W T hT z₀ n ℓ=some I}:=by
  letI : PolishSpace S₀ := W.polish
  letI : MeasurableSpace S₀ := W.mS
  letI : BorelSpace S₀ := W.borelS
  cases n with
  | zero=>
    have he:{ℓ:L₀|upperRead Q Ex u W T hT z₀ 0 ℓ=some I}=
      (evalAt Q u W T hT z₀ (leftRead Q 0))⁻¹' (AF).isle I:=by
      ext ℓ;exact point_fine_some Q Ex u W _ I
    rw[he]
    exact ((AF).closed I).measurableSet.preimage (eval_at_meas Q u W T hT z₀ _ (left_read_meas Q 0))
  | succ n=>
    have he:{ℓ:L₀|upperRead Q Ex u W T hT z₀ (n+1) ℓ=some I}=
      ((fun ℓ:L₀=>finishRead Q n ℓ.1)⁻¹' {none})ᶜ∩
        (evalAt Q u W T hT z₀ (rightRead Q n))⁻¹' (AF).isle I:=by
      ext ℓ
      by_cases h:finishRead Q n ℓ.1=none <;>
        simp [upperRead,h]
      exact point_fine_some Q Ex u W _ I
    rw[he]
    exact ((measurableSet_singleton none).preimage ((finish_read_meas Q n).comp measurable_fst)).compl.inter
      (((AF).closed I).measurableSet.preimage (eval_at_meas Q u W T hT z₀ _ (right_read_meas Q n)))

theorem upper_read_none_meas(n:ℕ):
    MeasurableSet {ℓ:L₀|upperRead Q Ex u W T hT z₀ n ℓ=none}:=by
  have he:{ℓ:L₀|upperRead Q Ex u W T hT z₀ n ℓ=none}=
      (⋃I:J₀,{ℓ:L₀|upperRead Q Ex u W T hT z₀ n ℓ=some I})ᶜ:=by
    ext ℓ
    simp only [mem_setOf_eq, mem_compl_iff, mem_iUnion]
    cases h:upperRead Q Ex u W T hT z₀ n ℓ with
    | none => exact ⟨fun _ ⟨I,hI⟩ => Option.some_ne_none I hI.symm,fun _=>rfl⟩
    | some I => exact ⟨fun hI=>False.elim (Option.some_ne_none I hI),fun hn=>False.elim (hn ⟨I,rfl⟩)⟩
  rw[he]
  exact (MeasurableSet.iUnion fun I=>upper_read_some_meas Q Ex u W T hT z₀ n I).compl

theorem actual_upper_read(ℓ:L₀)(n:ℕ)(hn:n≤(Z₀).len ℓ):
    upperRead Q Ex u W T hT z₀ n ℓ=(Z₀).v ℓ n:=by
  letI : PolishSpace S₀ := W.polish
  letI : MeasurableSpace S₀ := W.mS
  letI : BorelSpace S₀ := W.borelS
  cases n with
  | zero=>
    have h0:0<(W₀ ℓ.1).n:=(W₀ ℓ.1).pos
    have he:evalAt Q u W T hT z₀ (leftRead Q 0) ℓ=(Z₀).γ ℓ ((Z₀).c ℓ 0):=by
      change (V).pos (ℓ,leftRead Q 0 ℓ.1)=(Z₀).γ ℓ (c₀ Q ℓ 0)
      rw[c₀_eq Q ℓ 0 h0,(actual_field_eq Q ℓ.1 ⟨0,h0⟩).1]
      rfl
    change upperRead Q Ex u W T hT z₀ 0 ℓ=vertex Q Ex W.projCover gP W.Fcov W.Fproper T hT hComp ℓ 0
    simp only [upperRead]
    rw[he,vertex_src Q Ex W.projCover gP W.Fcov W.Fproper T hT hComp ℓ 0 h0]
    apply (point_fine_some Q Ex u W _ _).2
    exact actual_src_contact Q Ex W.projCover gP hFin W.Fcov W.Fproper T hT hComp W.Glocal W.area z₀ ℓ 0 h0
  | succ n=>
    have h0:n<(W₀ ℓ.1).n:=by change n+1≤(W₀ ℓ.1).n at hn;omega
    let j:Fin ((W₀ ℓ.1).n):=⟨n,h0⟩
    have hRead:finishRead Q n ℓ.1=(W₀ ℓ.1).tgt j:=(actual_field_eq Q ℓ.1 j).2.2.2
    have hV:=vertex_tgt Q Ex W.projCover gP hFin W.Fcov W.Fproper T hT hComp W.Glocal W.area z₀ ℓ n h0
    change (Z₀).v ℓ (n+1)=fineTarget Q Ex W.projCover gP (useg₀ ℓ n) at hV
    simp only [upperRead]
    rw[hV,hRead]
    cases ht:(W₀ ℓ.1).tgt j with
    |none=>
      simp only[if_pos rfl]
      exact (actual_useg_target_none Q Ex W.projCover gP W.Fcov W.Fproper T hT hComp ℓ j ht).symm
    |some q=>
      rw[if_neg (Option.some_ne_none q)]
      obtain ⟨I,hI,hHit⟩:=actual_tgt_inner_contact Q Ex W.projCover gP hFin W.Fcov W.Fproper T hT hComp W.Glocal W.area z₀ ℓ n h0 q ht
      rw[hI]
      apply (point_fine_some Q Ex u W _ I).2
      have he:evalAt Q u W T hT z₀ (rightRead Q n) ℓ=(Z₀).γ ℓ ((Z₀).d ℓ n):=by
        change (V).pos (ℓ,rightRead Q n ℓ.1)=(Z₀).γ ℓ (d₀ Q ℓ n)
        rw[d₀_eq Q ℓ n h0,(actual_field_eq Q ℓ.1 j).2.1]
        rfl
      exact he.symm ▸ hHit

/-- No readout assumption remains. These are the actual corrected
finite vertex readouts built from the finite physical contact ordinal,
literal measured height and the exact Galois frame closed islands. -/
def actualReadout:ActualReadout Q Ex u W T hT z₀ where
  len_meas:=(actual_length_meas Q).comp measurable_fst
  start_meas:=actual_start_read_meas Q Ex u W T hT z₀
  vread:=upperRead Q Ex u W T hT z₀
  vmeas:=upper_read_none_meas Q Ex u W T hT z₀
  vmeas_some:=upper_read_some_meas Q Ex u W T hT z₀
  exactV:=actual_upper_read Q Ex u W T hT z₀

variable {Dmax:ℕ}(hD:d^τ≤Dmax)
local notation "BB"=>PseudoPrepared.base hd C H D A b hneq Q hD
local notation "R"=>actualReadout Q Ex u W T hT z₀
local notation "BR"=>frameRim Q Ex u W
local notation "rawVis"=> (letI : PolishSpace S₀ := W.polish; letI : MeasurableSpace S₀ := W.mS; letI : BorelSpace S₀ := W.borelS; fun ℓ:L₀=>vis (fineSource Q Ex W.projCover gP) (fineTarget Q Ex W.projCover gP) (useg₀ ℓ))

/-- The complete Cover.meas_label, including m=0. -/
theorem actual_full_label_meas(k:ℕ)(a:ℕ→ℝ)(I₀:Option J₀)(h:Fin k→Option J₀)(c c':Fin k→Set L₀):
    MeasurableSet {ℓ:L₀|ℓ.1∈(BB).Long k a∧rawVis ℓ 0=I₀∧
      ∀j:Fin k,rawVis ℓ (hit (rawVis ℓ) (j+1))=h j∧(Z₀).pcls BR (j+1) ℓ=c j∧(Z₀).lcls BR (j+1) ℓ=c' j}:=by
  cases k with
  |zero=>
    have he:{ℓ:L₀|ℓ.1∈(BB).Long 0 a∧rawVis ℓ 0=I₀∧
      ∀j:Fin 0,rawVis ℓ (hit (rawVis ℓ) (j+1))=h j∧(Z₀).pcls BR (j+1) ℓ=c j∧(Z₀).lcls BR (j+1) ℓ=c' j}=
      Prod.fst⁻¹' (BB).Long 0 a∩{ℓ:L₀|(R).vread 0 ℓ=I₀}:=by
      ext ℓ
      simp only [mem_setOf_eq, mem_inter_iff, mem_preimage]
      have hv : rawVis ℓ 0 = (R).vread 0 ℓ := by
        exact (rawVis_vertex_eq Q Ex u W T hT z₀ ℓ 0 (Nat.zero_le _)).trans ((R).exactV ℓ 0 (Nat.zero_le _)).symm
      exact ⟨fun hℓ=>⟨hℓ.1,hv.symm.trans hℓ.2.1⟩,fun hℓ=>⟨hℓ.1,hv.trans hℓ.2,fun j=>Fin.elim0 j⟩⟩
    rw[he]
    refine ((ActualPrimitivePseudoBorelLong.actual_long_meas Q hD Ex 0 a).preimage measurable_fst).inter ?_
    cases I₀ with
    |none=>exact (R).vmeas 0
    |some I=>exact (R).vmeas_some 0 I
  |succ k=>
    exact actual_cover_meas_label Q Ex u W T hT z₀ R hD (k+1) (by omega) a
      (ActualPrimitivePseudoBorelLong.actual_long_meas Q hD Ex (k+1) a) I₀ h c c'

include z₀ in
theorem actual_full_term_meas(m:ℕ)(a:ℕ→ℝ)(k:ℕ)(hk:1≤k)(hkm:k≤m):
    MeasurableSet {z:L₀×ℝ|z.1.1∈(BB).Long m a∧
      z.2∈(BB).piece z.1.1 (hit (rawVis z.1) k-1)}:=
  actual_cover_meas_term Q Ex u W T hT z₀ R hD m a k hk hkm
    (ActualPrimitivePseudoBorelLong.actual_long_meas Q hD Ex m a)
    (ActualPrimitivePseudoBorelLong.actual_piece_bundle_meas Q hD)

end GeneralMultibrot.ActualPrimitivePseudoCoverActualReadout
