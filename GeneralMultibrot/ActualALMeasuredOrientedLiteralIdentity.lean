/- Exact affine real-coordinate bridge from the chosen earlier
completed source path to the SAME analytic earlier initial lift
used in the bridge corner/sheet metric tests. No second leaf,
representative, orientation or per-label initial branch.
Source-only recovery pending revalidation. -/
module
public import GeneralMultibrot.ActualALMeasuredH1GapDispatch
public import GeneralMultibrot.ActualALOrientedPhysicalCornerMass
public import GeneralMultibrot.ActualALCoherentMeasuredTimeFlow

@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.CanonicalActualALRealizationStep
open GeneralMultibrot.CanonicalActualCompleteLiftSegment GeneralMultibrot.ActualALPhysicalCornerMass
open GeneralMultibrot.ActualALCoherentEscapeInitialData GeneralMultibrot.ActualALCoherentMeasuredTimeFlow
open GeneralMultibrot.CanonicalCoreArea
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 1600000

variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
    {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}(A:PhysicalLagContext G V A₀ N)
    {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A i T')
    (P:RelativePhysicalMarkGeometry A M)(Z:CoarseMarkAtlas A M P)
    (B:ActualCoarseAtlas A M P Z)
    {l m:ℕ}{a:Fin m→Arc M.marked.B.S.P M.marked.B.S.h}
    (D:MeasuredCanonicalFamily M.marked.B.S.S a)
    (K:Fin m→Set ℂ)
    (H:∀k:Fin m,CoherentLeafTower A.time (D.X k) (D.q k) (K k))
    (R:∀t:Fin (l+1),AllTimePieceReturn A M l t.val)

/-- The same earlier analytic lift of the original label, including
both orientations of each selected literal affine subinterval.
`H` is one coherent family and the deepest `g` uses exactly H.L l. -/
theorem actual_AL_measured_oriented_literal_identity {ell:Fin m×ℝ}
    (g:CompleteTimeGoodLeaf A M P Z B D (fun k=>(H k).L l) R ell)
    {t:ℕ}(ht:t≤l)(st:I×I)(hst:st.1<st.2)(rev:Bool):
    let v:=actualSelectedDepthPath A ht g.γ g.γmem
    let β:=literalGap v st
    (∀r∈Ioo (0:ℝ) 1,linePt ell.2 r∈((H ell.1).L t).Good)∧
    ∀r∈Ioo (0:I) 1,actualALOrientPath rev β r=
      orientedLiteralGap D (fun k=>(H k).L t) ell ((st.1:ℝ),(st.2:ℝ)) rev (r:ℝ):=by
  intro v β
  obtain ⟨hGood,hExact⟩:=actual_AL_selected_depth_lifted_leaf_identity A ht (H ell.1) ell.2
    g.γ g.γmem g.complete g.literal
  refine ⟨hGood,?_⟩
  intro r hr
  let r':I:=actualALOrientTime rev r
  have hr':r'∈Ioo (0:I) 1:=actual_AL_orient_time_interior rev hr
  have hAff:Icc.convexComb st.1 st.2 r'∈Ioo st.1 st.2:=actual_contact_affine_mem_open hst hr'
  have hUnit:Icc.convexComb st.1 st.2 r'∈Ioo (0:I) 1:=
    ⟨lt_of_le_of_lt st.1.2.1 hAff.1,lt_of_lt_of_le hAff.2 st.2.2.2⟩
  have hReal:(r':ℝ)=actualALOrientReal rev (r:ℝ):=by cases rev <;> rfl
  have hParam:((Icc.convexComb st.1 st.2 r':I):ℝ)=orientedGapTime ((st.1:ℝ),(st.2:ℝ)) rev (r:ℝ):=by
    rw [Icc.coe_convexComb,actual_oriented_gap_time,hReal]
    ring
  change v (Icc.convexComb st.1 st.2 r')=
    ((H ell.1).L t).endpoint (linePt ell.2 (orientedGapTime ((st.1:ℝ),(st.2:ℝ)) rev (r:ℝ)))
  rw [hExact _ hUnit,hParam]

/-- Direct version for the bridge's ACTUAL chosen horizontal
initial data at two depths. Nonhorizontal rectangles need no lift
at all. The two seed families need not be definitionally equal:
the proven genuine low-seed and covering transfer identifies their
literal endpoints on the same original measured labels. -/
theorem actual_AL_measured_horizontal_oriented_literal_identity {ell:Fin m×ℝ}
    {t:ℕ}(ht:t≤l)[NeZero (towerPeriod 1 T'.relative (i+1))]
    (Q₁:HorizontalInitialData (A.time.A t) (A.time.A 0) (A.time.incAt 0 t (Nat.zero_le _))
      (relativeCoarsePhysical A M) (fun k=>(a k).e) (fun k=>(a k).f) (X:=D.X) (q:=D.q))
    (Q₂:HorizontalInitialData (A.time.A l) (A.time.A 0) (A.time.incAt 0 l (Nat.zero_le _))
      (relativeCoarsePhysical A M) (fun k=>(a k).e) (fun k=>(a k).f) (X:=D.X) (q:=D.q))
    (g:CompleteTimeGoodLeaf A M P Z B D Q₂.Lift R ell)
    (hHor:horizontal (fun k=>(a k).e) (fun k=>(a k).f) ell.1)
    (st:I×I)(hst:st.1<st.2)(rev:Bool):
    let v:=actualSelectedDepthPath A ht g.γ g.γmem
    let β:=literalGap v st
    (∀r∈Ioo (0:ℝ) 1,linePt ell.2 r∈(Q₁.Lift ell.1).Good)∧
    ∀r∈Ioo (0:I) 1,actualALOrientPath rev β r=
      orientedLiteralGap D Q₁.Lift ell ((st.1:ℝ),(st.2:ℝ)) rev (r:ℝ):=by
  intro v β
  have hStart:∀k j,(a k).e=some j→∀x∈Ioo 0 (D.X k),
      ∀O∈𝓝ˢ ((A.time.A 0).H '' relativeCoarsePhysical A M j),
        ∀ᶠ r:ℝ in 𝓝[>] 0,D.q k (linePt x r)∈O:=by
    intro k j hE x hx O hO
    apply D.start k x hx O
    change O∈physicalF (A.time.A 0).D (fun j=>(A.time.A 0).H '' relativeCoarsePhysical A M j) (a k).e
    rw [hE]
    exact hO
  have hTrans:=actual_horizontal_time_transfer (A.time.A 0) (A.time.A t) (A.time.A l)
    (A.time.incAt 0 t (Nat.zero_le _)) (A.time.incAt 0 l (Nat.zero_le _)) (A.time.incAt t l ht)
    (relativeCoarsePhysical A M) (G.nested_caps (Nat.zero_le _)) M.marked.coarseSub
    (fun k=>(a k).e) (fun k=>(a k).f) Q₁ Q₂
    (A.time.incAt_comp (Nat.zero_le t) ht) hStart ell.1 hHor
  have hGood:∀r∈Ioo (0:ℝ) 1,linePt ell.2 r∈(Q₁.Lift ell.1).Good:=fun r hr=>hTrans.1 (g.complete r hr)
  have hExact:∀r∈Ioo (0:I) 1,v r=(Q₁.Lift ell.1).endpoint (linePt ell.2 (r:ℝ)):=by
    intro r hr
    change (A.time.incAt t l ht).G (g.γ r)=_
    rw [g.literal r hr]
    exact hTrans.2 (g.complete _ hr)
  refine ⟨hGood,?_⟩
  intro r hr
  let r':I:=actualALOrientTime rev r
  have hr':r'∈Ioo (0:I) 1:=actual_AL_orient_time_interior rev hr
  have hAff:Icc.convexComb st.1 st.2 r'∈Ioo st.1 st.2:=actual_contact_affine_mem_open hst hr'
  have hUnit:Icc.convexComb st.1 st.2 r'∈Ioo (0:I) 1:=
    ⟨lt_of_le_of_lt st.1.2.1 hAff.1,lt_of_lt_of_le hAff.2 st.2.2.2⟩
  have hReal:(r':ℝ)=actualALOrientReal rev (r:ℝ):=by cases rev <;> rfl
  have hParam:((Icc.convexComb st.1 st.2 r':I):ℝ)=orientedGapTime ((st.1:ℝ),(st.2:ℝ)) rev (r:ℝ):=by
    rw [Icc.coe_convexComb,actual_oriented_gap_time,hReal]
    ring
  change v (Icc.convexComb st.1 st.2 r')=(Q₁.Lift ell.1).endpoint
    (linePt ell.2 (orientedGapTime ((st.1:ℝ),(st.2:ℝ)) rev (r:ℝ)))
  rw [hExact _ hUnit,hParam]

end GeneralMultibrot.ActualALMeasuredSelection
