/- Source-only: the fine closed endpoint labels of the measured flow
   are the SAME actual proper-segment labels uSrc and uTgt (transported
   by the exact fine/enlarged equivalence), not independent marks.
   Limits at 0 and 1 use explicit sequences of actual open parameters.
   An outer terminal never enters the regular closed-prefix argument. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoFineEndpointAndFree
public import GeneralMultibrot.ActualPrimitivePseudoLiteralUpperSegments
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Classical ENNReal
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitivePseudoPreparedSource GeneralMultibrot.ActualPrimitivePseudoPreparedPrefixLift
open GeneralMultibrot.ActualPrimitivePseudoMarkedCover GeneralMultibrot.ActualPrimitivePseudoPreparedIslandClamp
open GeneralMultibrot.ActualPrimitivePseudoRawUpperChain GeneralMultibrot.ActualPrimitivePseudoActualArch
open GeneralMultibrot.ActualPrimitivePseudoPhysicalIslandEquiv GeneralMultibrot.ActualPrimitivePseudoRetainedGapPasPass
open GeneralMultibrot.ActualPrimitivePseudoFlowRetainedGapPasPass GeneralMultibrot.ActualPrimitivePseudoFineEndpointAndFree
open GeneralMultibrot.ActualPrimitivePseudoTerminalPrefixExtension GeneralMultibrot.ActualPrimitivePseudoLiteralPrefixLift
open GeneralMultibrot.ActualPrimitivePseudoLiteralUpperSegments GeneralMultibrot.ActualPrimitivePseudoMeasuredFlowTest
open GeneralMultibrot.ActualPrimitivePseudoUpperLiftRep GeneralMultibrot.ActualPrimitivePseudoUpperSegmentCore
open GeneralMultibrot.ActualPrimitivePseudoUpperSegmentProjection GeneralMultibrot.ActualPrimitivePseudoUpperMarkedEnds
open GeneralMultibrot.ActualPrimitivePseudoThinFactorSurface GeneralMultibrot.ActualPrimitivePseudoIslandDown
open GeneralMultibrot.ActualPrimitivePseudoCountableCharts GeneralMultibrot.ActualPrimitivePseudoMarkedTower
open GeneralMultibrot.ActualPrimitiveWalkBaseData GeneralMultibrot.ActualPrimitiveRetainedPhysicalWalk
open GeneralMultibrot.ActualPrimitiveRetainedPrefixRegular
open GeneralMultibrot.ActualPrimitiveCycleIndex
open GeneralMultibrot.PrimitivePhysicalCyclicScale hiding phase
open GeneralMultibrot.PrimitiveQuantitative GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitivePseudoMeasuredSource (pseudoPrimaryIndex)
open GeneralMultibrot.ActualPrimitivePseudoThinEndProjection (downProjection)
open GeneralMultibrot.ActualPrimitivePseudoBaseMonodromy (ov)
namespace GeneralMultibrot.ActualPrimitivePseudoLiteralFineEndpoints
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 6000000
local notation "I₀"=>unitInterval

def lowSeq (n:ℕ):J:=⟨1/((n:ℝ)+2),by
  constructor
  · positivity
  · apply (div_lt_one (by positivity:(0:ℝ)<(n:ℝ)+2)).2
    linarith [Nat.cast_nonneg (α:=ℝ) n]⟩

def highSeq (n:ℕ):J:=⟨1-(lowSeq n:ℝ),sub_pos.2 (lowSeq n).property.2,
  sub_lt_self _ (lowSeq n).property.1⟩

theorem lowSeq_lim:Tendsto (fun n:ℕ=>(lowSeq n:ℝ)) atTop (𝓝 0):=by
  have h:=(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp (tendsto_add_atTop_nat 1)
  convert h using 1
  funext n
  simp [lowSeq,Function.comp_def,Nat.cast_add]
  <;> ring

theorem highSeq_lim:Tendsto (fun n:ℕ=>(highSeq n:ℝ)) atTop (𝓝 1):=by
  simpa [highSeq] using (tendsto_const_nhds (x:=(1:ℝ))).sub lowSeq_lim

variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{hd:2≤d}{U:Set ℂ}{K:Fin p→Set ℂ}{C:PhysicalHoles U K}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{H:Sys (physicalDomain U K) (physicalF U K) P h}
variable {m:ℕ}{a:Fin m→Arc P h}{D:MeasuredCanonicalFamily H a}
variable {κ Λ w Wout Cerr:ℝ}{A:Arcs p κ w Wout Cerr}{b:A.Arc→Arc P h}
variable {hneq:∀α β,α≠β→¬(b α).Eqv (b β)}
variable (Q:PseudoPrepared (τ:=τ) (c:=c) (φ:=φ) (Λ:=Λ) hd C H D A b hneq)
local instance : MeasurableSpace Q.W.data.Leaf:=Q.W.data.mLeaf
local notation "X₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) Q.O.outer
local notation "E₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.E (τ:=τ) Q.O.outer
local notation "π₀"=>π (τ:=τ) Q.O.outer
local notation "D₀"=>fun i:ZMod p=>small Q i
local notation "B₀"=>fun i:ZMod p=>large Q i (Rbig Q i)
local notation "W₀"=>Q.W.data.W
local notation "pidx"=>pseudoPrimaryIndex (τ:=τ) hd Q.e Q.W.data.start
variable (Ex:EndExhaustion (U:=U) (K:=K) P h)
variable {Y:Type}[TopologicalSpace Y][PolishSpace Y][MeasurableSpace Y][BorelSpace Y]
variable [LocallyPathConnectedSpace (GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) Q.O.outer)]{G:Y→(GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) Q.O.outer)}(hG:IsCoveringMap G)(hGp:IsProperMap G)
local notation "J₀"=>Island (G:=G) D₀
variable (hFin:Finite (Island (G:=G) (fun i:ZMod p=>small Q i)))
local notation "AF"=>fineArch Q Ex hG hFin
variable {F:Y→(GeneralMultibrot.ActualPrimitivePseudoMarkedCover.E (τ:=τ) Q.O.outer)}{e:ℕ}(hF:IsCoveringMap F)(hFp:IsProperMap F)
variable (T:ℕ→Chart F e)(hT:∀z:(GeneralMultibrot.ActualPrimitivePseudoMarkedCover.E (τ:=τ) Q.O.outer),∃k,z∈(T k).U)
variable (hComp:∀z,(π (τ:=τ) Q.O.outer) (F z)=G z)
local notation "Gℂ"=>fun z:Y=>(G z:ℂ)
variable (hLoc:∀z:Y,∃N∈𝓝 z,InjOn (fun z:Y=>(G z:ℂ)) N)
variable {AS:Measure Y}(hA:∀B,MeasurableSet B→AS B=∫⁻ y,((B∩(fun z:Y=>(G z:ℂ))⁻¹'{y}).encard:ℝ≥0∞))
variable (z₀:Y)(ℓ:Q.W.data.Leaf×Fin e)
variable (j:Fin (((Q.W.data.W) ℓ.1).n))
local notation "rep"=>physicalUpperRep Q hF hFp hG hGp hComp T hT Ex ℓ j
local notation "g₀"=>routePosition Q hG hF T hT hComp hLoc hA z₀ ℓ

/-- This equivalence is the proper-end label domain itself because
   TargetEndAtlas.R and RawUpperChain.Rbig are the same midpoint. -/
def fineEquiv:Island (G:=G) D₀≃GeneralMultibrot.ActualPrimitivePseudoUpperMarkedEnds.Isl Q G:=
  exactIslandEquiv D₀ B₀ (same_mark_closure Q) (same_mark_reflect Q Ex hG)
    (same_mark_disjoint Q) (same_mark_meets Q Ex hG)

def fineSource (s:USeg Q G):J₀:=
  (fineEquiv Q Ex hG).symm (uSrc Q G hG hGp Ex s)
def fineTarget(s:USeg Q G):Option J₀:=
  (uTgt Q G hG hGp Ex s).map (fineEquiv Q Ex hG).symm

def startFine:J₀:=(fineEquiv Q Ex hG).symm (startIsl Q G rep)
def finishFine(i:ZMod p)(he:(rep).tgt=some (phase i)):J₀:=
  (fineEquiv Q Ex hG).symm (finalInnerIsl Q G rep i he)

theorem startFine_phase:(startFine Q Ex hG hGp hF hFp T hT hComp ℓ j).1=ov (Q.e ((W₀ ℓ.1).src j)):=by
  have he:=congrArg Sigma.fst ((fineEquiv Q Ex hG).apply_symm_apply (startIsl Q G rep))
  exact he

theorem actual_rep_tgt:(rep).tgt=((W₀ ℓ.1).tgt j).map (fun k=>phase (ov (Q.e k))):=by
  let β:=lowerRep Q ℓ j
  have hβ:=to_thin_factor Q G F hComp β (liftedRep Q hF T hT ℓ j) (actual_lifted_rep_factor Q hF T hT ℓ j)
  have hPath:factorThin Q G F hComp ∘ (rep).path=β.path:=hβ
  have hPr:projectionThin Q G ∘ (rep).path=downProjection Q ∘ β.path:=by
    funext t
    rw [←hPath]
    exact (thin_factor_commutes Q G F hComp _).symm
  refine actual_high_end_label Q Ex β.path β.tgt (rep).tgt β.finish ?_
  obtain ⟨r,hr,hR⟩:=(rep).finish
  refine ⟨r,hr,fun t ht=>?_⟩
  have he:projectionThin Q G ((rep).path t)=downProjection Q (β.path t):=congrFun hPr t
  rw[←he];exact hR t ht

theorem finishFine_phase(i:ZMod p)(he:(rep).tgt=some (phase i)):
    (finishFine Q Ex hG hGp hF hFp T hT hComp ℓ j i he).1=i:=
  congrArg Sigma.fst ((fineEquiv Q Ex hG).apply_symm_apply (finalInnerIsl Q G rep i he))

/-- For every actual sufficiently low/high open proper parameter
   the literal point lies in the enlarged region of the already
   chosen proper-class fine label. -/
theorem low_sample_actual_big(t:J)(ht:(t:ℝ)<startRadius Q G rep):
    ((rep).path t).val∈bigIsland D₀ B₀ (startFine Q Ex hG hGp hF hFp T hT hComp ℓ j):=by
  have he:bigIsland D₀ B₀ (startFine Q Ex hG hGp hF hFp T hT hComp ℓ j)=(startIsl Q G rep).2.val:=
    congrArg (fun I:GeneralMultibrot.ActualPrimitivePseudoUpperMarkedEnds.Isl Q G=>I.2.val)
      ((fineEquiv Q Ex hG).apply_symm_apply (startIsl Q G rep))
  rw [he,actual_start_isl_at Q G rep t ht]
  exact mem_connectedComponentIn
    (true_target_low_inner Q G (rep).src ((rep).path t) (startRadius_low Q G rep t ht))

theorem high_sample_actual_big(i:ZMod p)(he:(rep).tgt=some (phase i))(t:J)
    (ht:1-endRadius Q G rep<(t:ℝ)):
    ((rep).path t).val∈bigIsland D₀ B₀ (finishFine Q Ex hG hGp hF hFp T hT hComp ℓ j i he):=by
  have hh:bigIsland D₀ B₀ (finishFine Q Ex hG hGp hF hFp T hT hComp ℓ j i he)=(finalInnerIsl Q G rep i he).2.val:=
    congrArg (fun I:GeneralMultibrot.ActualPrimitivePseudoUpperMarkedEnds.Isl Q G=>I.2.val)
      ((fineEquiv Q Ex hG).apply_symm_apply (finalInnerIsl Q G rep i he))
  rw [hh,actual_final_inner_at Q G rep i he t ht]
  exact mem_connectedComponentIn
    (true_target_low_inner Q G i ((rep).path t) (he ▸ endRadius_high Q G rep t ht))

/-- At the left endpoint of every genuine retained piece even if
   the right endpoint is outer, the literal prefix is regular. -/
theorem actual_left_extended:(W₀ ℓ.1).left j∈extendedHeight Q ℓ.1:=by
  let x:=((W₀ ℓ.1).left j+(W₀ ℓ.1).right j)/2
  have hlt:=((W₀ ℓ.1).bounds j).2.1
  have hx:x∈Ioo ((W₀ ℓ.1).left j) ((W₀ ℓ.1).right j):=by
    dsimp [x];constructor <;> linarith
  have hR:=actual_piece_prefix Q ℓ.1 j hx
  exact ⟨((W₀ ℓ.1).bounds j).1,Or.inl (hx.1.trans hR.2)⟩

/-- The right endpoint may only be included if its source mark is
   genuinely inner, including at the final terminal. -/
theorem actual_right_extended (q:Fin Q.q₀)(he:(W₀ ℓ.1).tgt j=some q):
    (W₀ ℓ.1).right j∈extendedHeight Q ℓ.1:=by
  have hC:∀j':Fin (Q.W.cert ℓ.1).W.n,∀q':Fin Q.q₀,
      (Q.W.cert ℓ.1).W.tgt j'=some q'→(Q.W.cert ℓ.1).W.right j'∈extendedHeight Q ℓ.1:=by
    intro j' q' hEq
    let V:=(Q.W.cert ℓ.1).W
    let k:=lastIdx (Q.W.cert ℓ.1)
    have hLast:V.right k=stop Q ℓ.1:=rfl
    refine ⟨((V.bounds j').1.trans (V.bounds j').2.1),?_⟩
    by_cases hh:j'=k
    · exact Or.inr ⟨by rw [hh,hLast],⟨q',by rwa [hh] at hEq⟩⟩
    · have hk:j'<k:=by
        have hle:j'.val≤k.val:=by change j'.val≤V.n-1;exact Nat.le_sub_one_of_lt j'.isLt
        exact lt_of_le_of_ne hle hh
      exact Or.inl ((V.order j' k hk).trans_lt ((V.bounds k).2.1.trans_le (le_of_eq hLast)))
  rw [Q.W.same ℓ.1] at hC
  exact hC j q he

def normExt(t:J):extendedHeight Q ℓ.1:=
  ⟨(normalTime Q ℓ j t).val,(normalTime Q ℓ j t).property.1,Or.inl (normalTime Q ℓ j t).property.2⟩

theorem rep_literal_extended(t:J):
    ((rep).path t).val=extendedPrefix Q hF T hT ℓ (normExt Q ℓ j t):=
  (actual_extended_prefix_same Q hF T hT ℓ (normalTime Q ℓ j t)).symm

def leftExt:extendedHeight Q ℓ.1:=⟨(W₀ ℓ.1).left j,actual_left_extended Q ℓ j⟩
def rightExt(q:Fin Q.q₀)(he:(W₀ ℓ.1).tgt j=some q):extendedHeight Q ℓ.1:=
  ⟨(W₀ ℓ.1).right j,actual_right_extended Q ℓ j q he⟩

theorem low_norm_lim:Tendsto (fun n=>normExt Q ℓ j (lowSeq n)) atTop (𝓝 (leftExt Q ℓ j)):=by
  rw [tendsto_subtype_rng]
  change Tendsto (fun n:ℕ=>(W₀ ℓ.1).left j+(lowSeq n:ℝ)*((W₀ ℓ.1).right j-(W₀ ℓ.1).left j))
    atTop (𝓝 ((W₀ ℓ.1).left j))
  simpa using (tendsto_const_nhds (x:=(W₀ ℓ.1).left j)).add
    (lowSeq_lim.mul_const ((W₀ ℓ.1).right j-(W₀ ℓ.1).left j))

theorem high_norm_lim(q:Fin Q.q₀)(he:(W₀ ℓ.1).tgt j=some q):
    Tendsto (fun n=>normExt Q ℓ j (highSeq n)) atTop (𝓝 (rightExt Q ℓ j q he)):=by
  rw [tendsto_subtype_rng]
  change Tendsto (fun n:ℕ=>(W₀ ℓ.1).left j+(highSeq n:ℝ)*((W₀ ℓ.1).right j-(W₀ ℓ.1).left j))
    atTop (𝓝 ((W₀ ℓ.1).right j))
  have h:=(tendsto_const_nhds (x:=(W₀ ℓ.1).left j)).add
    (highSeq_lim.mul_const ((W₀ ℓ.1).right j-(W₀ ℓ.1).left j))
  have he':(W₀ ℓ.1).left j+1*((W₀ ℓ.1).right j-(W₀ ℓ.1).left j)=(W₀ ℓ.1).right j:=by ring
  simpa only [he'] using h

/-- True completed initial contact of the measured flow is in the
   chosen proper-segment's actual fine source closure. -/
theorem actual_flow_left_fine:
    g₀ ((W₀ ℓ.1).left j)∈(AF).isle (startFine Q Ex hG hGp hF hFp T hT hComp ℓ j):=by
  let I:=startFine Q Ex hG hGp hF hFp T hT hComp ℓ j
  have hEq:g₀ ((W₀ ℓ.1).left j)=extendedPrefix Q hF T hT ℓ (leftExt Q ℓ j):=
    routePosition_extended Q hG hF T hT hComp hLoc hA z₀ ℓ (leftExt Q ℓ j)
  have hPhys:(F (g₀ ((W₀ ℓ.1).left j)):ℂ)∈closure (Q.e ((W₀ ℓ.1).src j)).val:=by
    rw [hEq,actual_extended_prefix_factor]
    change Q.W.data.g ℓ.1 ((W₀ ℓ.1).left j)∈closure (Q.e ((W₀ ℓ.1).src j)).val
    have hs:=((W₀ ℓ.1).seg j).start
    have he:((W₀ ℓ.1).seg j).γ 0=Q.W.data.g ℓ.1 ((W₀ ℓ.1).left j):=by
      simpa using ((W₀ ℓ.1).seg j).eq (0:I₀)
    rwa [he] at hs
  have hLim:Tendsto (fun n:ℕ=>((rep).path (lowSeq n)).val) atTop (𝓝 (g₀ ((W₀ ℓ.1).left j))) :=by
    rw [hEq]
    have ht:=(extendedPrefix Q hF T hT ℓ).continuous.continuousAt.tendsto.comp (low_norm_lim Q ℓ j)
    simpa only [Function.comp_def,←rep_literal_extended Q Ex hG hGp hF hFp T hT hComp ℓ j] using ht
  have hEv:∀ᶠ n:ℕ in atTop,(lowSeq n:ℝ)<startRadius Q G rep:=
    lowSeq_lim.eventually (isOpen_Iio.mem_nhds (startRadius_pos Q G rep))
  have hTail:∀ᶠ n:ℕ in atTop,((rep).path (lowSeq n)).val∈bigIsland D₀ B₀ I:=
    hEv.mono (fun n hn=>low_sample_actual_big Q Ex hG hGp hF hFp T hT hComp ℓ j (lowSeq n) hn)
  exact actual_completed_endpoint_fine Q Ex hG hFin F hComp I ((W₀ ℓ.1).src j)
    (startFine_phase Q Ex hG hGp hF hFp T hT hComp ℓ j) hPhys hLim hTail

/-- Exact marked terminal contact of the actual measured flow, with
   the true inner source target and its same proper-end label.
   No statement is made for an outer terminal. -/
theorem actual_flow_right_fine(q:Fin Q.q₀)(he:(W₀ ℓ.1).tgt j=some q):
    let i:=ov (Q.e q)
    let ht:(rep).tgt=some (phase i):=by rw [actual_rep_tgt Q Ex hG hGp hF hFp T hT hComp ℓ j,he];rfl
    g₀ ((W₀ ℓ.1).right j)∈(AF).isle (finishFine Q Ex hG hGp hF hFp T hT hComp ℓ j i ht):=by
  intro i ht
  let I:=finishFine Q Ex hG hGp hF hFp T hT hComp ℓ j i ht
  have hEq:g₀ ((W₀ ℓ.1).right j)=extendedPrefix Q hF T hT ℓ (rightExt Q ℓ j q he):=
    routePosition_extended Q hG hF T hT hComp hLoc hA z₀ ℓ (rightExt Q ℓ j q he)
  have hPhys:(F (g₀ ((W₀ ℓ.1).right j)):ℂ)∈closure (Q.e q).val:=by
    rw [hEq,actual_extended_prefix_factor]
    change Q.W.data.g ℓ.1 ((W₀ ℓ.1).right j)∈closure (Q.e q).val
    have hs:=((W₀ ℓ.1).seg j).finish
    have hr:((W₀ ℓ.1).seg j).γ 1=Q.W.data.g ℓ.1 ((W₀ ℓ.1).right j):=by
      rw [((W₀ ℓ.1).seg j).eq (1:I₀)]
      congr 1
      change (W₀ ℓ.1).left j+1*((W₀ ℓ.1).right j-(W₀ ℓ.1).left j)=(W₀ ℓ.1).right j
      ring
    rwa [hr,he] at hs
  have hLim:Tendsto (fun n:ℕ=>((rep).path (highSeq n)).val) atTop (𝓝 (g₀ ((W₀ ℓ.1).right j))) :=by
    rw [hEq]
    have ht':=(extendedPrefix Q hF T hT ℓ).continuous.continuousAt.tendsto.comp (high_norm_lim Q ℓ j q he)
    simpa only [Function.comp_def,←rep_literal_extended Q Ex hG hGp hF hFp T hT hComp ℓ j] using ht'
  have hRadius:1-endRadius Q G rep<1:=sub_lt_self _ (endRadius_pos Q G rep)
  have hEv:∀ᶠ n:ℕ in atTop,1-endRadius Q G rep<(highSeq n:ℝ):=
    highSeq_lim.eventually (isOpen_Ioi.mem_nhds hRadius)
  have hTail:∀ᶠ n:ℕ in atTop,((rep).path (highSeq n)).val∈bigIsland D₀ B₀ I:=
    hEv.mono (fun n hn=>high_sample_actual_big Q Ex hG hGp hF hFp T hT hComp ℓ j i ht (highSeq n) hn)
  exact actual_completed_endpoint_fine Q Ex hG hFin F hComp I q
    (finishFine_phase Q Ex hG hGp hF hFp T hT hComp ℓ j i ht) hPhys hLim hTail



/-- Exact quotient class, with the actual finite index (not a
   different representative or a translated leaf). -/
theorem useg_actual_index:
    useg Q hF hFp hG hGp hComp T hT Ex ℓ j.val=ActualPrimitivePseudoUpperSegmentCore.mk Q G rep:=by
  unfold useg
  rw [index_eq Q.e pidx Q.W.data.g W₀ ℓ.1 j.isLt] <;> rfl

theorem actual_useg_source_fine:
    fineSource Q Ex hG hGp (useg Q hF hFp hG hGp hComp T hT Ex ℓ j.val)=
      startFine Q Ex hG hGp hF hFp T hT hComp ℓ j:=by
  rw [useg_actual_index Q Ex hG hGp hF hFp T hT hComp ℓ j] <;> rfl

theorem actual_useg_target_fine(q:Fin Q.q₀)(he:(W₀ ℓ.1).tgt j=some q):
    let i:=ov (Q.e q)
    let ht:(rep).tgt=some (phase i):=by rw [actual_rep_tgt Q Ex hG hGp hF hFp T hT hComp ℓ j,he];rfl
    fineTarget Q Ex hG hGp (useg Q hF hFp hG hGp hComp T hT Ex ℓ j.val)=
      some (finishFine Q Ex hG hGp hF hFp T hT hComp ℓ j i ht):=by
  intro i ht
  rw [useg_actual_index Q Ex hG hGp hF hFp T hT hComp ℓ j]
  change (finishIsl Q G rep).map (fineEquiv Q Ex hG).symm=_
  rw [finishIsl_some Q G rep i ht] <;> rfl

theorem actual_useg_target_none(he:(W₀ ℓ.1).tgt j=none):
    fineTarget Q Ex hG hGp (useg Q hF hFp hG hGp hComp T hT Ex ℓ j.val)=none:=by
  have ht:(rep).tgt=none:=by rw [actual_rep_tgt Q Ex hG hGp hF hFp T hT hComp ℓ j,he];rfl
  rw [useg_actual_index Q Ex hG hGp hF hFp T hT hComp ℓ j]
  change (finishIsl Q G rep).map (fineEquiv Q Ex hG).symm=_
  rw [finishIsl_none Q G rep ht] <;> rfl

/-- The Wk.free condition for the same measured flow and every
   genuine retained open interval. Affine inverse of the original
   gap (RawGap.inner) supplies the downstairs thin-exterior fact. -/
theorem actual_flow_retained_free {s:ℝ}(hs:s∈Ioo ((W₀ ℓ.1).left j) ((W₀ ℓ.1).right j))(I:J₀):
    g₀ s∉(AF).isle I:=by
  let t:Ioo (0:ℝ) (stop Q ℓ.1):=⟨s,actual_piece_prefix Q ℓ.1 j hs⟩
  have hEq:g₀ s=literalPrefix Q hF T hT ℓ t:=
    routePosition_literal Q hG hF T hT hComp hLoc hA z₀ ℓ t
  have hz:(F (g₀ s):ℂ)∈sourceExterior Q:=by
    rw [hEq,actual_literal_prefix_factor Q hF T hT ℓ t]
    change Q.W.data.g ℓ.1 s∈sourceExterior Q
    exact actual_completed_gap_open_interval ((W₀ ℓ.1).bounds j).2.1
      ((W₀ ℓ.1).seg j).γ ((W₀ ℓ.1).seg j).eq ((W₀ ℓ.1).seg j).inner hs
  exact actual_free_from_thin_source Q Ex hG hFin F hComp hz I
end GeneralMultibrot.ActualPrimitivePseudoLiteralFineEndpoints
