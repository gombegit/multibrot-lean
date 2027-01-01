/-  The same selected AL original transverse family produces its
literal original earlier path and its true second-sewn prefix at
either selected test depth. Neither the selected old rectangle,
the retained labels, the actual split nor the DoubleEmbedding is
reselected. Positive split is the genuine H4 geometry hypothesis. -/
module
public import GeneralMultibrot.ActualB13CompleteRecordAtFixedLag
public import GeneralMultibrot.ActualALSelectedRawPhysicalPrefix
public import GeneralMultibrot.ActualDLRelativeSelectedEarlier
public import GeneralMultibrot.ActualALRetainedTransverseMass
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology MeasureTheory unitInterval
open scoped ENNReal
open GeneralMultibrot GeneralMultibrot.ActualALMeasuredSelection
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualALBoundedModelCellTower GeneralMultibrot.ActualALNoncircularConstants
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.FoliatedRectangleFlow GeneralMultibrot.ActualALRetainedTransverseMass
open GeneralMultibrot.ActualDLDoubleSewnPrefixSeed
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualDLMaximalInitialLift
open GeneralMultibrot.ActualALMeasuredSelection
open GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.CanonicalActualMarkedSmoothCoordinate
open GeneralMultibrot.ParameterRaysCore (ExteriorData)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 4200000

variable {d b:ℕ}{hd:2≤d}{E:ExteriorData d}{c:ℂ}
    {U:BoundedTower hd E c b}{T:PhysicalTower d hd E c c 1}
    {S:∀n,ControlledStage U n}{M:∀n,ShiftedModelMarkedSystem S n}
    {X:ActualRecordPhysicalProfile T M}{j i:ℕ}{δ:ℝ}{Par:Parameters d b δ}
    (Sel:ActualFixedLagSelectedRecord X j i Par)

local notation "R" => Sel.selection
local notation "p" => towerPeriod 1 Sel.T'.relative (i+1)
local instance selectedPeriodNonzero : NeZero (towerPeriod 1 Sel.T'.relative (i+1)) :=
  ⟨by have := Sel.hp; omega⟩
local notation "l" => Par.S*p
local notation "k" => Sel.selection.selected.k
local notation "TL" => transverse Sel.selection.selected.Ret k
local notation "Kb" => relativeCoarsePhysical Sel.A Sel.Rel

-- The retained index has one exact physical rectangle and original
-- transverse real label, with its actual lower and upper endpoints.
theorem actual_selected_record_original_rectangle (hδ:0<δ)(hδ':δ<1/8):
    5<((R).Mrect k).M.R.W∧(R).D.X k=((R).Mrect k).M.R.W-2∧
      (∀w∈FoliatedRectangleFlow.Bx ((R).D.X k),(R).D.q k w=Sel.Rel.marked.B.S.P ((R).a k).e (((R).Mrect k).M.R.Φ (w+1)))∧
      TL⊆Ioo 0 ((R).D.X k)∧
      ENNReal.ofReal ((1-δ)*(R).D.X k)≤volume TL:=by
  letI:NeZero p:=⟨by have:=Sel.hp;omega⟩
  have hx:3<(R).D.X k:=by
    have h:=(R).selected.big
    have h6:3<6/δ:=(lt_div_iff₀ hδ).2 (by linarith)
    exact h6.trans_le h
  have hw:5<((R).Mrect k).M.R.W:=by
    have he:=(R).D.width_eq k
    rw[(R).rectEq] at he
    by_contra! h
    have hle:max (0:ℝ) (((R).Mrect k).M.R.W-2)≤3:=max_le (by norm_num) (by linarith)
    have hle':(R).D.X k≤3:=by rw[he];exact hle
    exact (not_lt_of_ge hle') hx
  have hW:(R).D.X k=((R).Mrect k).M.R.W-2:=by rw[(R).D.width_eq,(R).rectEq,max_eq_right (by linarith)]
  have hBase:∀w∈FoliatedRectangleFlow.Bx ((R).D.X k),(R).D.q k w=Sel.Rel.marked.B.S.P ((R).a k).e (((R).Mrect k).M.R.Φ (w+1)):=by
    intro w hw'
    rw[(R).D.chart_eq,(R).rectEq]
  have hSub:TL⊆Ioo 0 ((R).D.X k):=actual_transverse_subset (R).D.X k
    (fun ell he=>⟨Finset.mem_singleton.1 ((R).selected.sub he).2.1,((R).selected.sub he).2.2⟩)
  exact ⟨hw,hW,hBase,hSub,(R).selected.transverseMass⟩

theorem actual_selected_record_whole_reserve:
    18*(R).m*b^2+3*(p+1)*b^2≤l:=by
  have hp:1≤p:=by have:=Sel.hp;omega
  have hb:18*(R).m*b^2≤252*p*b^2:=by
    have h:=(R).count
    exact Nat.mul_le_mul_right _ (by omega)
  have hp':3*(p+1)*b^2≤6*p*b^2:=by
    exact Nat.mul_le_mul_right _ (by omega)
  have hS:258*b^2≤Par.S:=by have:=Par.horizon;omega
  have hS':(258*b^2)*p≤Par.S*p:=Nat.mul_le_mul_right _ hS
  nlinarith

/-- Before a positive split is known, retain the actual raw earlier
leaf with its physical endpoints and regular original projection.
The completed earlier path is smooth on the entire open interval
by its genuine holomorphic inclusion, not by assuming its
piecewise contact decomposition is smooth. -/
theorem actual_selected_record_raw_earlier_family
    (t:ℕ)(ht:t≤l){u:ℕ}
    (Tst:letI:NeZero p:=⟨by have:=Sel.hp;omega⟩
      ActualTimeTestPacket Sel.A Sel.Rel Sel.P Sel.Z Sel.B Sel.U₁ Sel.C₁ Sel.hp
        (R).D (R).Mrect t ht (R).initial (R).returns (R).H1 (R).Good (R).Leaf (R).Wset (R).GC (R).x u)
    (Gap:letI:NeZero p:=⟨by have:=Sel.hp;omega⟩
      ∀x:TL,ActualTimeUniqueGap Sel.A Sel.Rel Sel.P Sel.Z Sel.B Sel.U₁ Sel.C₁ Sel.hp
        (R).D (R).Mrect t ht (R).initial (R).returns (R).H1 (R).Good (R).Leaf (R).Wset (R).GC (R).x Tst
          ⟨(k,x.val),((R).selected.sub x.property).1.1⟩):
    letI:NeZero p:=⟨by have:=Sel.hp;omega⟩
    let γ:=fun x:TL=>actualSelectedDepthPath Sel.A ht
      ((R).Leaf ⟨(k,x.val),((R).selected.sub x.property).1.1⟩).γ
      ((R).Leaf ⟨(k,x.val),((R).selected.sub x.property).1.1⟩).γmem
    let v:=fun (x:TL)(u:ℝ)=>γ x (Set.projIcc 0 1 zero_le_one u)
    (∀x:TL,DifferentiableOn ℝ (v x) (Ioo 0 1))∧
    (∀x:TL,MapsTo (v x) (Icc 0 1) (Sel.A.time.A t).D)∧
    (∀x:TL,∀u∈Ioo (0:ℝ) 1,(Sel.A.time.incAt 0 t (Nat.zero_le _)).G (v x u)=(R).D.q k (linePt x u))∧
    (∀x:TL,∃p₀∈Kb (R).selected.Ref.ref.Dmod.arc.e,∃p₁∈Kb (R).selected.Ref.ref.Dmod.arc.f,
      v x 0=(Sel.A.time.A t).H p₀∧v x 1=(Sel.A.time.A t).H p₁)∧
    (∀x:TL,0≤((Gap x).st.1:ℝ)∧((Gap x).st.1:ℝ)<((Gap x).st.2:ℝ)∧((Gap x).st.2:ℝ)≤1):=by
  classical
  letI:NeZero p:=⟨by have:=Sel.hp;omega⟩
  intro γ v
  let i₀:=(R).selected.Ref.ref.Dmod.arc.e
  let i₁:=(R).selected.Ref.ref.Dmod.arc.f
  have hOne(x:TL):=
    actual_AL_raw_selected_earlier_leaf Sel.A Sel.Rel Sel.P Sel.Z Sel.B Sel.U₁ Sel.C₁ Sel.hp
      (R).D (R).Mrect t ht (R).initial (R).returns (R).H1 (R).Good (R).Leaf
      ⟨(k,x.val),((R).selected.sub x.property).1.1⟩ (R).rectEq
      (actual_selected_record_whole_reserve Sel) i₀ i₁ (R).selected.Ref.near (R).selected.Ref.far
  have hm(x:TL):MapsTo (v x) (Icc 0 1) (Sel.A.time.A t).D:=fun u hu=>(hOne x).2.1 _
  have hP(x:TL):∀u∈Ioo (0:ℝ) 1,(Sel.A.time.incAt 0 t (Nat.zero_le _)).G (v x u)=(R).D.q k (linePt x u):=by
    intro u hu
    let r:I:=⟨u,hu.1.le,hu.2.le⟩
    change (Sel.A.time.incAt 0 t (Nat.zero_le _)).G (γ x (Set.projIcc 0 1 zero_le_one u))=_
    rw[show Set.projIcc 0 1 zero_le_one u=r from projIcc_of_mem _ r.property]
    exact (hOne x).2.2.1 r ⟨hu.1,hu.2⟩
  have hv(x:TL):Continuous (v x):=(γ x).continuous.comp continuous_projIcc
  have hD(x:TL):DifferentiableOn ℝ (v x) (Ioo 0 1):=by
    apply actual_selected_smooth_analytic_lift (Sel.A.time.A t).Dopen
      (Sel.A.time.incAt 0 t (Nat.zero_le _)).diff
      (Sel.A.time.incAt 0 t (Nat.zero_le _)).regular
    · exact (((R).D.rect.hol k).restrictScalars ℝ).comp (by fun_prop)
        (fun _ hr=>GeneralMultibrot.CanonicalQuadCore.bx_pt ((R).Leaf ⟨(k,x.val),((R).selected.sub x.property).1.1⟩).leafMem hr)
    · exact (hv x).continuousOn
    · exact (hm x).mono_left Ioo_subset_Icc_self
    · exact hP x
  have hEnds(x:TL):∃p₀∈Kb i₀,∃p₁∈Kb i₁,v x 0=(Sel.A.time.A t).H p₀∧v x 1=(Sel.A.time.A t).H p₁:=by
    obtain ⟨p₀,hp₀,p₁,hp₁,h0,h1⟩:=(hOne x).2.2.2
    refine ⟨p₀,hp₀,p₁,hp₁,?_,?_⟩
    · change γ x (Set.projIcc 0 1 zero_le_one 0)=_
      rw[show Set.projIcc 0 1 zero_le_one (0:ℝ)=(0:I) from projIcc_of_mem _ (by norm_num)]
      exact h0
    · change γ x (Set.projIcc 0 1 zero_le_one 1)=_
      rw[show Set.projIcc 0 1 zero_le_one (1:ℝ)=(1:I) from projIcc_of_mem _ (by norm_num)]
      exact h1
  exact ⟨hD,hm,hP,hEnds,fun x=>⟨(Gap x).st.1.property.1,(Gap x).contact.2.2.1,(Gap x).st.2.property.2⟩⟩

/-- With the genuine earlier double-sewn compact and positive split,
the whole retained transverse family is materialized on its single
actual PrefixSeed. The exact earlier v formula is retained for
every label; this gives later Mid assembly its literal inputs. -/
theorem actual_selected_record_literal_prefix_family
    (RetL:Set ℝ)(hRet:RetL⊆TL)
    (t:ℕ)(ht:t≤l){u:ℕ}
    (Tst:letI:NeZero p:=⟨by have:=Sel.hp;omega⟩
      ActualTimeTestPacket Sel.A Sel.Rel Sel.P Sel.Z Sel.B Sel.U₁ Sel.C₁ Sel.hp
        (R).D (R).Mrect t ht (R).initial (R).returns (R).H1 (R).Good (R).Leaf (R).Wset (R).GC (R).x u)
    (Gap:letI:NeZero p:=⟨by have:=Sel.hp;omega⟩
      ∀x:RetL,ActualTimeUniqueGap Sel.A Sel.Rel Sel.P Sel.Z Sel.B Sel.U₁ Sel.C₁ Sel.hp
        (R).D (R).Mrect t ht (R).initial (R).returns (R).H1 (R).Good (R).Leaf (R).Wset (R).GC (R).x Tst
          ⟨(k,x.val),((R).selected.sub (hRet x.property)).1.1⟩)
    (hPositive:∀x:RetL,0<((Gap x).st.1:ℝ))
    {Y Bphys:Set ℂ}(C:FilledEnd Y ((Sel.A.time.A t).H '' Bphys))
    (hBK:Bphys⊆(X.G j).K t)
    (hBase:Kb (R).selected.Ref.ref.Dmod.arc.e⊆Bphys)
    (hZ:Y⊆(Sel.A.time.A t).D):
    letI:NeZero p:=⟨by have:=Sel.hp;omega⟩
    ∃Seed:PrefixSeed (r:=(R).D.X k) (q:=(R).D.q k) (B₀:=Kb (R).selected.Ref.ref.Dmod.arc.e)
      (Sel.A.time.A t) (Sel.A.time.A 0) (Sel.A.time.incAt 0 t (Nat.zero_le _)) C,
    ∃G:RetL→SelectedLaggedPrefix (Sel.A.time.A t) (Sel.A.time.A 0)
      (Sel.A.time.incAt 0 t (Nat.zero_le _)) C Seed,
      (∀x,(G x).x=x.val)∧
      (∀x,(G x).p∈Bphys)∧
      (∀x:RetL,∀u:ℝ,(G x).v u=
        actualSelectedDepthPath Sel.A ht ((R).Leaf ⟨(k,x.val),((R).selected.sub (hRet x.property)).1.1⟩).γ
          ((R).Leaf ⟨(k,x.val),((R).selected.sub (hRet x.property)).1.1⟩).γmem (Set.projIcc 0 1 zero_le_one u))∧
      ∃J:∀x,LiteralSecondPrefix (G x),
        ∀x:RetL,(G x).s=((Gap x).st.1:ℝ):=by
  classical
  letI:NeZero p:=⟨by have:=Sel.hp;omega⟩
  let i₀:=(R).selected.Ref.ref.Dmod.arc.e
  let i₁:=(R).selected.Ref.ref.Dmod.arc.f
  have hBase₀:Kb i₀⊆Bphys∩(X.G j).K 0:=
    fun z hz=>⟨hBase hz,Sel.Rel.marked.coarseSub i₀ hz⟩
  obtain ⟨Seed⟩:=actual_double_sewn_prefix_seed (Sel.A.time.A t) (Sel.A.time.A 0)
    (Sel.A.time.incAt 0 t (Nat.zero_le _)) C hBK hBase₀ hZ ((R).D.rect.hol k)
  have hOne(x:RetL):=
    actual_AL_materialize_positive_prefix Sel.A Sel.Rel Sel.P Sel.Z Sel.B Sel.U₁ Sel.C₁ Sel.hp
      (R).D (R).Mrect t ht (R).initial (R).returns (R).H1 (R).Good (R).Leaf (R).Wset (R).GC (R).x Tst
      ⟨(k,x.val),((R).selected.sub (hRet x.property)).1.1⟩ (Gap x)
      (R).rectEq (R).lower (actual_selected_record_whole_reserve Sel) i₀ i₁ (R).selected.Ref.near (R).selected.Ref.far
      (hPositive x) C hBase Seed
  choose G hx hs hv hJ using hOne
  exact ⟨Seed,G,hx,fun x=>hBase (G x).hp,hv,fun x=>Classical.choice (hJ x),hs⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
