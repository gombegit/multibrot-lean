/- Recovery source: genuine marked lower initial lifts through the
nonproper inclusion, terminal exact earlier-cap preimage, and Borel
escaping labels restricted to actual horizontal original rectangles.
No assumed physical point landing at either ideal boundary. -/
module
public import GeneralMultibrot.ActualALCompleteFixedDiagram
public import GeneralMultibrot.ActualALCoherentInitialLift
public import GeneralMultibrot.ActualALEscapeTerminalSmallPrefix
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory
open scoped Classical ENNReal
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualNestedFilledEndInclusion
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.ActualALMeasuredSelection GeneralMultibrot.ActualALIncompletePrefix
open GeneralMultibrot.ActualDLMaximalInitialLift
namespace GeneralMultibrot.ActualALCoherentEscapeInitialData
set_option autoImplicit false
set_option maxHeartbeats 3000000

variable {Y Y' K K':Set ℂ}(A:FilledEnd Y K)(B:FilledEnd Y' K')(Inc:NestedInclusion A B)
variable {p m:ℕ}[NeZero p](C:Fin p→Set ℂ)
variable (hC:∀i,C i⊆K')(hCc:∀i,IsCompact (C i))(hCn:∀i,(C i).Nonempty)
variable {X:Fin m→ℝ}{q:Fin m→ℂ→ℂ}
variable (e f:Fin m→Option (Fin p))
variable (hd:∀i,DifferentiableOn ℂ (q i) (FoliatedRectangleFlow.Bx (X i)))
variable (hLo:∀i k,e i=some k→∀x∈Ioo 0 (X i),∀O∈𝓝ˢ (B.H ''C k),(q i)⁻¹'O∈𝓝[FoliatedRectangleFlow.Bx (X i)] (x:ℂ))
variable (hHi:∀i k,f i=some k→∀x∈Ioo 0 (X i),∀O∈𝓝ˢ (B.H ''C k),(q i)⁻¹'O∈𝓝[FoliatedRectangleFlow.Bx (X i)] ((x:ℂ)+I))

def horizontal(i:Fin m):Prop:=(e i).isSome=true∧(f i).isSome=true
def nearPhase(i:Fin m):Fin p:=(e i).getD 0
def farPhase(i:Fin m):Fin p:=(f i).getD 0
theorem actual_near_phase(i:Fin m)(hi:horizontal e f i):e i=some (nearPhase e i):=by
  cases he:e i with
  | none=>simp[horizontal,he] at hi
  | some k=>simp[nearPhase,he]
theorem actual_far_phase(i:Fin m)(hi:horizontal e f i):f i=some (farPhase f i):=by
  cases hf:f i with
  | none=>simp[horizontal,hf] at hi
  | some k=>simp[farPhase,hf]

theorem actual_line_lower {W x:ℝ}(hx:x∈Ioo 0 W):
    Tendsto (linePt x) (𝓝[>] (0:ℝ)) (𝓝[FoliatedRectangleFlow.Bx W] (x:ℂ)):=by
  refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
  · simpa [linePt] using ((linePt_continuous x).continuousAt.tendsto (x:=(0:ℝ))).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  · exact (Filter.eventually_mem_set.mpr (Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num))).mono (fun t ht=>by
      change (linePt x t).re∈Ioo 0 W∧(linePt x t).im∈Ioo (0:ℝ) 1
      simpa only[linePt_re,linePt_im] using And.intro hx ht)
theorem actual_line_upper {W x:ℝ}(hx:x∈Ioo 0 W):
    Tendsto (linePt x) (𝓝[<] (1:ℝ)) (𝓝[FoliatedRectangleFlow.Bx W] ((x:ℂ)+I)):=by
  refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
  · simpa [linePt] using ((linePt_continuous x).continuousAt.tendsto (x:=(1:ℝ))).mono_left (nhdsWithin_le_nhds (s:=Iio 1))
  · exact (Filter.eventually_mem_set.mpr (Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num))).mono (fun t ht=>by
      change (linePt x t).re∈Ioo 0 W∧(linePt x t).im∈Ioo (0:ℝ) 1
      simpa only[linePt_re,linePt_im] using And.intro hx ht)

structure HorizontalInitialData where
  Lift:∀i,MarkedInitialLift (X i) (q i) Inc.G A.D
  domain:∀i,horizontal e f i→(Lift i).L=FoliatedRectangleFlow.Bx (X i)∩(q i)⁻¹'(B.H ''Inc.O)
  seed:∀i,horizontal e f i→(Lift i).seed=(invFunOn Inc.G (A.H ''Inc.O))∘q i
  low:∀i,horizontal e f i→∀x∈Ioo 0 (X i),∃η>0,∃s∈Ioo (0:ℝ) 1,
    ∀x'∈Metric.ball x η,∀t∈Ioc 0 s,linePt x' t∈(Lift i).L
  start:∀i,horizontal e f i→∀x∈Ioo 0 (X i),∀O∈𝓝ˢ (A.H '' C (nearPhase e i)),
    ∀ᶠ t:ℝ in 𝓝[>] 0,linePt x t∈(Lift i).Good∧(Lift i).endpoint (linePt x t)∈O

include hd hLo hC in
theorem actual_horizontal_initial_data:Nonempty (HorizontalInitialData A B Inc C e f (X:=X) (q:=q)):=by
  have hL(i:Fin m):∃L:MarkedInitialLift (X i) (q i) Inc.G A.D,
      (horizontal e f i→L.L=FoliatedRectangleFlow.Bx (X i)∩(q i)⁻¹'(B.H ''Inc.O))∧
      (horizontal e f i→L.seed=(invFunOn Inc.G (A.H ''Inc.O))∘q i)∧
      (horizontal e f i→∀x∈Ioo 0 (X i),∃η>0,∃s∈Ioo (0:ℝ) 1,
       ∀x'∈Metric.ball x η,∀t∈Ioc 0 s,linePt x' t∈L.L)∧
      (horizontal e f i→∀x∈Ioo 0 (X i),∀O∈𝓝ˢ (A.H '' C (nearPhase e i)),
       ∀ᶠ t:ℝ in 𝓝[>] 0,linePt x t∈L.Good∧L.endpoint (linePt x t)∈O):=by
    by_cases hi:horizontal e f i
    · let k:=nearPhase e i
      have hk:e i=some k:=actual_near_phase e f i hi
      have hStart:∀x∈Ioo 0 (X i),∀O∈𝓝ˢ (B.H ''C k),∀ᶠ t:ℝ in 𝓝[>] 0,q i (linePt x t)∈O:=
        fun x hx O hO=>(actual_line_lower hx).eventually (hLo i k hk x hx O hO)
      obtain ⟨L,hDomain,hSeed,hU,hS⟩:=actual_AL_initial_lift_same_collar A B Inc (hC k) (hd i) (hLo i k hk) hStart
      exact ⟨L,fun _=>hDomain,fun _=>hSeed,fun _=>hU,fun _=>hS⟩
    · let L:MarkedInitialLift (X i) (q i) Inc.G A.D:={
        Dopen:=A.Dopen
        qdiff:=hd i
        fdiff:=Inc.diff
        fregular:=Inc.regular
        L:=∅
        Lopen:=isOpen_empty
        Lsub:=empty_subset _
        seed:=id
        seeddiff:=differentiable_id.differentiableOn
        seedmaps:=mapsTo_empty _ _
        seed_eq:=fun z hz=>False.elim hz }
      exact ⟨L,fun h=>False.elim (hi h),fun h=>False.elim (hi h),
        fun h=>False.elim (hi h),fun h=>False.elim (hi h)⟩
  choose L hD hS h₁ h₂ using hL
  exact ⟨⟨L,hD,hS,h₁,h₂⟩⟩

variable (Q:HorizontalInitialData A B Inc C e f (X:=X) (q:=q))
def terminal(i:Fin m):Set ℂ:=A.H '' C (farPhase f i)
def horizontalBad:Set (Fin m×ℝ):={ell|horizontal e f ell.1∧ell.2∈escapingLabels (Q.Lift ell.1) (terminal A C f ell.1)}
theorem actual_horizontal_bad_meas:MeasurableSet (horizontalBad A B Inc C e f Q):=by
  have hH:MeasurableSet {ell:Fin m×ℝ|horizontal e f ell.1}:=
    (Set.toFinite {i:Fin m|horizontal e f i}).measurableSet.preimage measurable_fst
  exact hH.inter (actual_escaping_family_measurable Q.Lift (terminal A C f))

include hC hCc hCn hHi in
theorem actual_horizontal_bad_escapes:
    ∀ell∈horizontalBad A B Inc C e f Q,∃τ:ℝ,0<τ∧τ≤1∧fiber (Q.Lift ell.1) ell.2=Ioo 0 τ∧
      ∀C':Set ℂ,IsCompact C'→C'⊆A.D→∀ᶠ t:ℝ in 𝓝[<] τ,(Q.Lift ell.1).endpoint (linePt ell.2 t)∉C':=by
  intro ell hB
  let k:=farPhase f ell.1
  let T:=A.H '' C k
  let O:=A.H '' Inc.O
  have hk:f ell.1=some k:=actual_far_phase e f ell.1 hB.1
  obtain ⟨hOo,hOD,hInj,hKO,hImO⟩:=actual_AL_nested_common_initial_collar A B Inc
  have hT:Inc.G ''T=B.H ''C k:=by
    rw[image_image]
    exact image_congr (fun z hz=>Inc.phys z (Inc.KO (hC k hz)))
  have hInv:A.D∩Inc.G⁻¹'(Inc.G ''T)⊆T:=by rw[hT,Inc.earlier _ (hC k)]
  have hLim:Tendsto (targetLeaf (q ell.1) ell.2) (𝓝[<] 1) (𝓝ˢ (Inc.G ''T)):=by
    rw[hT]
    intro V hV
    exact (actual_line_upper hB.2.1).eventually (hHi ell.1 k hk ell.2 hB.2.1 V hV)
  have hNon:=actual_seed_nonempty (Q.Lift ell.1) ell.2 hB.2.1 (Q.low ell.1 hB.1 ell.2 hB.2.1)
  exact actual_escaping_maximal_height (Q.Lift ell.1) hB.2 hNon
    ((hCc k).image A.H.continuous) ((hCn k).image A.H) (image_mono ((hC k).trans Inc.KO)) hOo hOD hInj hInv hLim

theorem actual_horizontal_bad_start:
    ∀ell∈horizontalBad A B Inc C e f Q,∀O∈𝓝ˢ (A.H '' C (nearPhase e ell.1)),
      ∀ᶠ t:ℝ in 𝓝[>] 0,linePt ell.2 t∈(Q.Lift ell.1).Good∧(Q.Lift ell.1).endpoint (linePt ell.2 t)∈O:=
  fun ell hB=>Q.start ell.1 hB.1 ell.2 hB.2.1

end GeneralMultibrot.ActualALCoherentEscapeInitialData
