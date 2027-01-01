/- Source-only corrected-map integration; not a post-recovery kernel lock. -/
/- Literal proper source/target end transport and actual upper proper-homotopy segment quotient. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoUpperMarkedEnds
public import GeneralMultibrot.ActualPrimitivePseudoSkippedUpperBridge
public import GeneralMultibrot.ActualPrimitivePseudoProjectedNontrivial
@[expose] public section
section
/- Verbatim originally uncompiled ActualPrimitivePseudoThinEndProjection SHA256 897f16647c722abc09d53be9192c4da3ef8949ec1234e58ea07a9c0a962ae1c6. -/
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.ActualPrimitivePseudoPreparedSource
open GeneralMultibrot.ActualPrimitivePhysicalCollarClamp GeneralMultibrot.ActualPrimitivePseudoSkippedUpperBridge GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph
open GeneralMultibrot.ActualPrimitivePseudoThinFactorSurface GeneralMultibrot.ActualPrimitivePseudoTargetEndAtlas
open GeneralMultibrot.PrimitivePhysicalCyclicScale GeneralMultibrot.ActualPrimitivePseudoBaseMonodromy
open GeneralMultibrot.ActualPrimitivePseudoMarkedTower GeneralMultibrot.PolynomialCovering GeneralMultibrot.PrimitiveQuantitative
open GeneralMultibrot.PrimitiveCanonicalProperClass GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.RouteArcCount
namespace GeneralMultibrot.ActualPrimitivePseudoThinEndProjection
set_option maxHeartbeats 3400000
set_option Elab.async false

variable {p:ℕ}{U:Set ℂ}{K:Fin p→Set ℂ}{P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
variable (C:PhysicalHoles U K)(H:Sys (physicalDomain U K) (physicalF U K) P h)

include C H in
/-- Every true filled low collar below its complete strip height
has compact closure inside the original physical outer domain.
A compact core neighborhood and one compact period band suffice. -/
theorem actual_low_filled_compact_buffer (i:Fin p){R:ℝ}(hR:0<R)(hRh:R<h (some i)):
    ∃W:Set ℂ,IsCompact W∧W⊆U∧fill (K:=K) (P:=P) i R⊆W:=by
  obtain ⟨V,hVc,hKv,hVU⟩:=exists_compact_between (C.compact i) C.openU (C.sub i)
  have hvN:interior V∈physicalF U K (some i):=isOpen_interior.mem_nhdsSet.mpr hKv
  obtain ⟨δ,hδ,hLow⟩:=(H.af (some i)).low (interior V) hvN
  let B:=Icc (0:ℝ) 1 ×ℂ Icc δ R
  have hBS:B⊆S (h (some i)):=fun z hz=>⟨hδ.trans_le hz.2.1,hz.2.2.trans_lt hRh⟩
  have hBcomp:IsCompact B:=isCompact_Icc.reProdIm isCompact_Icc
  let W:=V∪P (some i) '' B
  have hWC:IsCompact W:=hVc.union (hBcomp.image_of_continuousOn ((H.af (some i)).diff.continuousOn.mono hBS))
  have hWU:W⊆U:=union_subset hVU (fun z hz=>by obtain ⟨v,hv,rfl⟩:=hz;exact ((H.af (some i)).maps (hBS hv)).1)
  refine ⟨W,hWC,hWU,?_⟩
  rintro z (hz|⟨v,hv,rfl⟩)
  · exact Or.inl (interior_subset (hKv hz))
  · have hvh:v∈S (h (some i)):=S_mono hRh.le hv
    by_cases hlow:v.im<δ
    · exact Or.inl (interior_subset (hLow v hvh hlow))
    · let n:ℤ:=-⌊v.re⌋
      let u:=v+(n:ℂ)
      have huR:u.re=v.re-(⌊v.re⌋:ℝ):=by simp [u,n,sub_eq_add_neg]
      have huI:u.im=v.im:=by simp [u]
      have huB:u∈B:=by
        change u.re∈Icc 0 1∧u.im∈Icc δ R
        rw [huR,huI]
        exact ⟨⟨sub_nonneg.2 (Int.floor_le _),(Int.fract_lt_one _).le⟩,le_of_not_gt hlow,hv.2.le⟩
      exact Or.inr ⟨u,huB,(H.af (some i)).per hvh n⟩

variable {d τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{hd:2≤d}
variable {C H}
variable {m:ℕ}{a:Fin m→Arc P h}{D:MeasuredCanonicalFamily H a}
variable {κ Λ w Wout Cerr:ℝ}{A:Arcs p κ w Wout Cerr}{b:A.Arc→Arc P h}
variable {hneq:∀α β,α≠β→¬(b α).Eqv (b β)}
variable (Q:PseudoPrepared (τ:=τ) (c:=c) (φ:=φ) (Λ:=Λ) hd C H D A b hneq)
local notation "F₀"=>(criticalIter d c∘φ)^[τ*p]
local notation "Uₙ"=>F₀ ⁻¹' U

def downProjection : sourceExterior Q→trimmed H Q.L Q.r:=fun z=>
  ⟨F₀ z.val,by have hz:=z.property;change z.val∈physicalDomain Uₙ (fun j:Fin Q.q₀=>closure (Q.e j).val) at hz;rw [Q.he] at hz;exact hz⟩

theorem down_projection_coordinate (z:sourceExterior Q):(downProjection Q z).val=F₀ z.val:=rfl

/-- True proper source inner end maps to its determined actual
target phase via the genuine low collars in the same Prepared atlas. -/
theorem actual_inner_source_to_target (Ex:EndExhaustion (U:=U) (K:=K) P h)
    (β:J→sourceExterior Q)(j:Fin Q.q₀)
    (hLow:∀ε>0,∃r>0,∀t:J,(t:ℝ)<r→(β t:ℂ)∈Q.Ps (some j) '' S ε):
    ∃r>0,∀t:J,(t:ℝ)<r→downProjection Q (β t)∈endSet Q (some (phase (ov (Q.e j)))):=by
  let i:=ov (Q.e j)
  let R:=R Q (some (phase i))
  have hR:=radius_bounds Q (some (phase i))
  obtain ⟨L,hL⟩:=actual_source_low_into_large Q j R hR.2.1 hR.2.2 Ex
  obtain ⟨r,hr,h⟩:=hLow (L.k (some j)) (L.pos _)
  refine ⟨r,hr,fun t ht=>?_⟩
  have hV:=hL (β t) (h t ht)
  rcases hV with hK|hP
  · exact False.elim ((downProjection Q (β t)).property.1.2 (mem_iUnion.2 ⟨phase i,hK⟩))
  · exact hP

/-- Outer actual source end cannot approach any inner target phase
collar, because that full collar lies in a compact buffer inside U. -/
theorem actual_outer_source_not_inner_target
    (β:J→sourceExterior Q)
    (hLow:∀ε>0,∃r>0,∀t:J,(t:ℝ)<r→(β t:ℂ)∈Q.Ps none '' S ε)
    (i:ZMod p)(hTarget:∃r>0,∀t:J,(t:ℝ)<r→downProjection Q (β t)∈endSet Q (some (phase i))):False:=by
  let R:=R Q (some (phase i))
  have hR:0<R:=(radius_bounds Q _).1
  have hRh:R<h (some (phase i)):=((radius_bounds Q _).2.2.trans_le (Q.L.half _)).trans (half_lt_self (H.pos _))
  obtain ⟨W,hW,hWU,hFill⟩:=actual_low_filled_compact_buffer C H (phase i) hR hRh
  let V:=F₀ ⁻¹' W
  have hVc:IsCompact V:=(PseudoMarked.iterate_proper (c:=c) (φ:=φ) hd (τ*p)).isCompact_preimage hW
  have hVU:V⊆Uₙ:=preimage_mono hWU
  have hMem:Vᶜ∈physicalF Uₙ (fun j:Fin Q.q₀=>closure (Q.e j).val) none:=⟨V,hVU,hVc,subset_rfl⟩
  obtain ⟨δ,hδ,hAvoid⟩:=(Q.Hs.af none).low Vᶜ hMem
  let ε:=min δ (Q.hs none)/2
  have hε:0<ε:=half_pos (lt_min hδ (Q.Hs.pos none))
  obtain ⟨s,hs,hS⟩:=hLow ε hε
  obtain ⟨r,hr,hR⟩:=hTarget
  obtain ⟨u,hu,hu'⟩:=choose_low_time hs hr
  obtain ⟨z,hz,he⟩:=hS u hu
  have hzH:z∈S (Q.hs none):=S_mono ((half_lt_self (lt_min hδ (Q.Hs.pos none))).le.trans (min_le_right _ _)) hz
  have hzδ:z.im<δ:=hz.2.trans ((half_lt_self (lt_min hδ (Q.Hs.pos none))).trans_le (min_le_left _ _))
  have hV:(β u:ℂ)∉V:=he ▸ hAvoid z hzH hzδ
  exact hV (hFill (Or.inr (hR u hu')))

/-- Exact actual source/target end-label equality for arbitrary proper
downstairs path, once its true labels are selected by the complete
collar exhaustions. -/
theorem actual_low_end_label (Ex:EndExhaustion (U:=U) (K:=K) P h)
    (β:J→sourceExterior Q)(j:Option (Fin Q.q₀))(e:Option (Fin p))
    (hLow:∀ε>0,∃r>0,∀t:J,(t:ℝ)<r→(β t:ℂ)∈Q.Ps j '' S ε)
    (hTarget:∃r>0,∀t:J,(t:ℝ)<r→downProjection Q (β t)∈endSet Q e):
    e=j.map (fun j=>phase (ov (Q.e j))):=by
  cases j with
  | none=>
    cases e with
    | none=>rfl
    | some k=>
      let i:=ZMod.finEquiv p k
      have hi:phase i=k:=by simp [i,phase]
      have hT:∃r>0,∀t:J,(t:ℝ)<r→downProjection Q (β t)∈endSet Q (some (phase i)):=by rwa [hi]
      exact False.elim (actual_outer_source_not_inner_target Q β hLow i hT)
  | some j=>
    obtain ⟨r,hr,hR⟩:=actual_inner_source_to_target Q Ex β j hLow
    obtain ⟨s,hs,hS⟩:=hTarget
    by_contra hn
    obtain ⟨t,ht,ht'⟩:=choose_low_time hs hr
    exact disjoint_left.1 (end_disjoint Q hn) (hS t ht) (hR t ht')
end GeneralMultibrot.ActualPrimitivePseudoThinEndProjection
end

section
/- Verbatim originally uncompiled ActualPrimitivePseudoUpperSegmentCore SHA256 d3ca721aa0c7163d0ef6b3acf61d5a3f756bb39ff6e5b34e228d157d45a47508. -/
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitivePseudoPreparedSource GeneralMultibrot.ActualPrimitivePseudoThinFactorSurface
open GeneralMultibrot.ActualPrimitivePseudoMarkedCover GeneralMultibrot.ActualPrimitivePseudoMarkedTower
open GeneralMultibrot.ActualPrimitivePseudoTargetEndAtlas
open GeneralMultibrot.ActualPrimitivePseudoMarkedCover GeneralMultibrot.ActualPrimitivePseudoUpperMarkedEnds
open GeneralMultibrot.PrimitivePhysicalCyclicScale GeneralMultibrot.PrimitiveActualRegularCover
open GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.RouteArcCount GeneralMultibrot.PrimitiveCanonicalProperClass
open GeneralMultibrot.PrimitiveQuantitative GeneralMultibrot.ActualPrimitivePseudoProjectedNontrivial GeneralMultibrot.ActualPrimitiveProperClassEquiv
namespace GeneralMultibrot.ActualPrimitivePseudoUpperSegmentCore
set_option maxHeartbeats 3800000
set_option Elab.async false
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{hd:2≤d}{U:Set ℂ}{K:Fin p→Set ℂ}{C:PhysicalHoles U K}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{H:Sys (physicalDomain U K) (physicalF U K) P h}
variable {m:ℕ}{a:Fin m→Arc P h}{D:MeasuredCanonicalFamily H a}
variable {κ Λ w Wout Cerr:ℝ}{A:Arcs p κ w Wout Cerr}{b:A.Arc→Arc P h}
variable {hneq:∀α β,α≠β→¬(b α).Eqv (b β)}
variable (Q:PseudoPrepared (τ:=τ) (c:=c) (φ:=φ) (Λ:=Λ) hd C H D A b hneq)
local notation "X₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) Q.O.outer
variable {S:Type}[TopologicalSpace S]

structure Rep (G:S→X₀) where
  path:J→upperThin Q G
  proper:IsProperMap path
  nontriv:¬PTriv path
  src:ZMod p
  tgt:Option (Fin p)
  start:∃r>0,∀t:J,(t:ℝ)<r→projectionThin Q G (path t)∈endSet Q (some (phase src))
  finish:∃r>0,∀t:J,1-r<(t:ℝ)→projectionThin Q G (path t)∈endSet Q tgt

def startRadius (G:S→X₀) (s:Rep Q G):ℝ:=s.start.choose
def endRadius (G:S→X₀) (s:Rep Q G):ℝ:=s.finish.choose

theorem startRadius_pos (G:S→X₀) (s:Rep Q G):0<startRadius Q G s:=s.start.choose_spec.1
theorem endRadius_pos (G:S→X₀) (s:Rep Q G):0<endRadius Q G s:=s.finish.choose_spec.1

theorem startRadius_low (G:S→X₀) (s:Rep Q G)(t:J)(ht:(t:ℝ)<startRadius Q G s):
    projectionThin Q G (s.path t)∈endSet Q (some (phase s.src)):=s.start.choose_spec.2 t ht
theorem endRadius_high (G:S→X₀) (s:Rep Q G)(t:J)(ht:1-endRadius Q G s<(t:ℝ)):
    projectionThin Q G (s.path t)∈endSet Q s.tgt:=s.finish.choose_spec.2 t ht

def startSample (G:S→X₀) (s:Rep Q G):J:=(choose_low_time (startRadius_pos Q G s) one_pos).choose
def endSample (G:S→X₀) (s:Rep Q G):J:=(choose_high_time (endRadius_pos Q G s) one_pos).choose
theorem startSample_low (G:S→X₀) (s:Rep Q G):(startSample Q G s:ℝ)<startRadius Q G s:=
  (choose_low_time (startRadius_pos Q G s) one_pos).choose_spec.1
theorem endSample_high (G:S→X₀) (s:Rep Q G):1-endRadius Q G s<(endSample Q G s:ℝ):=
  (choose_high_time (endRadius_pos Q G s) one_pos).choose_spec.1

def startIsl (G:S→X₀) (s:Rep Q G):Isl Q G:=islAt Q G s.src (s.path (startSample Q G s)).val
  (true_target_low_inner Q G s.src (s.path (startSample Q G s))
    (startRadius_low Q G s _ (startSample_low Q G s)))

theorem actual_start_isl_at (G:S→X₀) (s:Rep Q G)(t:J)(ht:(t:ℝ)<startRadius Q G s):
    startIsl Q G s=islAt Q G s.src (s.path t).val (true_target_low_inner Q G s.src _ (startRadius_low Q G s t ht)):=
  (islAt_eq Q G _ _).2
    (actual_upper_low_component Q G s.src s.path s.proper.continuous (fun t ht=>startRadius_low Q G s t ht)
      (startSample_low Q G s) ht)

def finalInnerIsl (G:S→X₀) (s:Rep Q G)(i:ZMod p)(he:s.tgt=some (phase i)):Isl Q G:=
  islAt Q G i (s.path (endSample Q G s)).val
    (true_target_low_inner Q G i _ (he ▸ endRadius_high Q G s _ (endSample_high Q G s)))

theorem actual_final_inner_at (G:S→X₀) (s:Rep Q G)(i:ZMod p)(he:s.tgt=some (phase i))(t:J)(ht:1-endRadius Q G s<(t:ℝ)):
    finalInnerIsl Q G s i he=islAt Q G i (s.path t).val (true_target_low_inner Q G i _ (he ▸ endRadius_high Q G s t ht)):=
  (islAt_eq Q G _ _).2 (actual_upper_high_component Q G i s.path s.proper.continuous
    (fun v hv=>he ▸ endRadius_high Q G s v hv) (endSample_high Q G s) ht)

def finishIsl (G:S→X₀) (s:Rep Q G):Option (Isl Q G):=
  if he:∃i:ZMod p,s.tgt=some (phase i) then
    some (finalInnerIsl Q G s he.choose he.choose_spec)
  else none

theorem finishIsl_none (G:S→X₀) (s:Rep Q G)(he:s.tgt=none):finishIsl Q G s=none:=by
  have hNot:¬∃i:ZMod p,s.tgt=some (phase i):=by rw [he];simp
  rw [finishIsl,dif_neg hNot]
theorem finishIsl_some (G:S→X₀) (s:Rep Q G)(i:ZMod p)(he:s.tgt=some (phase i)):
    finishIsl Q G s=some (finalInnerIsl Q G s i he):=by
  have hExists:∃i:ZMod p,s.tgt=some (phase i):=⟨i,he⟩
  rw [finishIsl,dif_pos hExists]
  have hj:hExists.choose=i:=(ZMod.finEquiv p).symm.injective (Option.some.inj (hExists.choose_spec.symm.trans he))
  generalize_proofs hJ
  cases hj
  rfl

/-- Proper homotopy of true upper representatives preserves both
literal target-end labels. -/
theorem actual_upper_end_labels (G:S→X₀)(hG:IsCoveringMap G)(hGp:IsProperMap G)(Ex:EndExhaustion (U:=U) (K:=K) P h) {s t:Rep Q G}(hh:PHom s.path t.path):
    s.src=t.src∧s.tgt=t.tgt:=by
  obtain ⟨B,hB,hB0,hB1⟩:=hh
  let F:=projectionThin Q G ∘ B
  have hF:IsProperMap F:=(actual_thin_projection_cover Q G hG hGp).2.comp hB
  obtain ⟨r,hr,hR⟩:=actual_target_uniform_low Q Ex hF (some (phase s.src))
    (by obtain ⟨r,hr,h⟩:=s.start;exact ⟨r,hr,fun u hu=>by change projectionThin Q G (B (0,u))∈_;rw [hB0];exact h u hu⟩)
  obtain ⟨q,hq,hQ⟩:=actual_target_uniform_high Q Ex hF s.tgt
    (by obtain ⟨r,hr,h⟩:=s.finish;exact ⟨r,hr,fun u hu=>by change projectionThin Q G (B (0,u))∈_;rw [hB0];exact h u hu⟩)
  obtain ⟨u,hu,hu'⟩:=choose_low_time hr (startRadius_pos Q G t)
  obtain ⟨v,hv,hv'⟩:=choose_high_time hq (endRadius_pos Q G t)
  have hL:projectionThin Q G (t.path u)∈endSet Q (some (phase s.src)):=by
    rw [←hB1];exact hR 1 u hu
  have hE:projectionThin Q G (t.path v)∈endSet Q s.tgt:=by
    rw [←hB1];exact hQ 1 v hv
  have hls:some (phase s.src)=some (phase t.src):=by
    by_contra hn;exact disjoint_left.1 (end_disjoint Q hn) hL (startRadius_low Q G t u hu')
  have hts:s.tgt=t.tgt:=by
    by_contra hn;exact disjoint_left.1 (end_disjoint Q hn) hE (endRadius_high Q G t v hv')
  exact ⟨(ZMod.finEquiv p).symm.injective (Option.some.inj hls),hts⟩

/-- Proper homotopy preserves actual upper initial and terminal
islands because the uniform lifted tails remain in their genuine
enlarged punctured inverse components. -/
theorem actual_upper_islands_preserved (G:S→X₀)(hG:IsCoveringMap G)(hGp:IsProperMap G)(Ex:EndExhaustion (U:=U) (K:=K) P h) {s t:Rep Q G}(hh:PHom s.path t.path):
    startIsl Q G s=startIsl Q G t∧finishIsl Q G s=finishIsl Q G t:=by
  have hE:=actual_upper_end_labels Q G hG hGp Ex hh
  obtain ⟨B,hB,hB0,hB1⟩:=hh
  obtain ⟨r,hr,hR⟩:=actual_upper_homotopy_low Q G hG hGp Ex B hB s.src
    (by obtain ⟨r,hr,h⟩:=s.start;exact ⟨r,hr,fun u hu=>by rw [hB0];exact h u hu⟩)
  obtain ⟨u,hu,hu'⟩:=choose_low_time hr (lt_min (startRadius_pos Q G s) (startRadius_pos Q G t))
  have hs:u.val<startRadius Q G s:=hu'.trans_le (min_le_left _ _)
  have ht:u.val<startRadius Q G t:=hu'.trans_le (min_le_right _ _)
  refine ⟨?_,?_⟩
  · rw [actual_start_isl_at Q G s u hs,actual_start_isl_at Q G t u ht]
    have hc:=hR u hu
    rw [hB0,hB1] at hc
    have hi:islAt Q G s.src (s.path u).val (true_target_low_inner Q G s.src _ (startRadius_low Q G s u hs))=
        islAt Q G s.src (t.path u).val (by rw [hE.1];exact true_target_low_inner Q G t.src _ (startRadius_low Q G t u ht)) :=
      (islAt_eq Q G _ _).2 hc
    simpa only [hE.1] using hi
  · cases he:s.tgt with
    | none=>rw [finishIsl_none Q G s he,finishIsl_none Q G t (hE.2.symm.trans he)]
    | some j=>
      let i:=ZMod.finEquiv p j
      have hi:phase i=j:=by simp [i,phase]
      have hS:s.tgt=some (phase i):=by rwa [hi]
      have hT:t.tgt=some (phase i):=hE.2.symm.trans hS
      obtain ⟨r,hr,hR⟩:=actual_upper_homotopy_high Q G hG hGp Ex B hB i
        ⟨endRadius Q G s,endRadius_pos Q G s,fun u hu=>by rw [hB0];exact hS ▸ endRadius_high Q G s u hu⟩
      obtain ⟨v,hv,hv'⟩:=choose_high_time hr (lt_min (endRadius_pos Q G s) (endRadius_pos Q G t))
      have hs:1-endRadius Q G s<(v:ℝ):=by linarith [min_le_left (endRadius Q G s) (endRadius Q G t)]
      have ht:1-endRadius Q G t<(v:ℝ):=by linarith [min_le_right (endRadius Q G s) (endRadius Q G t)]
      rw [finishIsl_some Q G s i hS,finishIsl_some Q G t i hT,actual_final_inner_at Q G s i hS v hs,actual_final_inner_at Q G t i hT v ht]
      congr 1
      have hc:=hR v hv
      rw [hB0,hB1] at hc
      exact (islAt_eq Q G _ _).2 hc

variable [T2Space S][FirstCountableTopology S]

def segmentSetoid (G:S→X₀) : Setoid (Rep Q G) where
  r s t:=PHom s.path t.path
  iseqv:=⟨fun s=>phom_refl s.proper,fun h=>phom_symm h,fun h k=>phom_trans h k⟩

def USeg (G:S→X₀) := Quotient (segmentSetoid Q G)

def mk (G:S→X₀) (s:Rep Q G):USeg Q G:=Quotient.mk _ s

def uSrc (G:S→X₀)(hG:IsCoveringMap G)(hGp:IsProperMap G)(Ex:EndExhaustion (U:=U) (K:=K) P h):USeg Q G→Isl Q G:=Quotient.lift (startIsl Q G) (fun _ _ h=>(actual_upper_islands_preserved Q G hG hGp Ex h).1)
def uTgt (G:S→X₀)(hG:IsCoveringMap G)(hGp:IsProperMap G)(Ex:EndExhaustion (U:=U) (K:=K) P h):USeg Q G→Option (Isl Q G):=Quotient.lift (finishIsl Q G) (fun _ _ h=>(actual_upper_islands_preserved Q G hG hGp Ex h).2)
end GeneralMultibrot.ActualPrimitivePseudoUpperSegmentCore

end

