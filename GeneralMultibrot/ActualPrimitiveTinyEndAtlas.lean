/- Uniform actual proper-homotopy tails in the genuinely thinner
collars just outside the marked fine contours. The compact core
is obtained from the whole physical exterior and the exact
prepared trim, not assumed. -/
module
public import GeneralMultibrot.ActualPrimitiveUpperEndAndLiftChain
public import GeneralMultibrot.ActualPrimitiveRim
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped unitInterval
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitivePreparedSource GeneralMultibrot.ActualPrimitiveTargetEndAtlas
open GeneralMultibrot.ActualPrimitiveThinFactorSurface GeneralMultibrot.ActualPrimitiveRim
open GeneralMultibrot.ActualPrimitiveRawUpperChain GeneralMultibrot.PrimitiveProperHomotopyTails
open GeneralMultibrot.PrimitivePhysicalCyclicScale GeneralMultibrot.PrimitiveActualLowSystem
open GeneralMultibrot.ActualPrimitiveProperEndExhaustion GeneralMultibrot.PrimitiveQuantitative
open GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph (trimmed)
namespace GeneralMultibrot.ActualPrimitiveTinyEndAtlas
set_option maxHeartbeats 2400000
set_option Elab.async false
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{hd:2≤d}{U:Set ℂ}{K:Fin p→Set ℂ}{C:PhysicalHoles U K}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{H:Sys (physicalDomain U K) (physicalF U K) P h}
variable {m:ℕ}{a:Fin m→Arc P h}{D:MeasuredCanonicalFamily H a}
variable {w Wout Cerr:ℝ}{A:Arcs p 1 w Wout Cerr}{b:A.Arc→Arc P h}
variable {hneq:∀α β,α≠β→¬(b α).Eqv (b β)}
variable (Q:Prepared (τ:=τ) (c:=c) hd C H D A b hneq)

def tinyR (e:Option (Fin p)):ℝ:=match e with
  | none=>(R Q none)/2
  | some i=>Q.r (some i)+min (Q.r (some i)) (R Q (some i)-Q.r (some i))/8
theorem tiny_bounds (e:Option (Fin p)):0<tinyR Q e∧Q.r e<tinyR Q e∧tinyR Q e<R Q e:=by
  cases e with
  | none=>
    have hp:0<R Q none:=(radius_bounds Q none).1
    exact ⟨half_pos hp,by rw [Q.hrZero];exact half_pos hp,half_lt_self hp⟩
  | some i=>
    have hr:0<Q.r (some i):=Q.hrPos i
    have hR:Q.r (some i)<R Q (some i):=(radius_bounds Q (some i)).2.1
    let μ:=min (Q.r (some i)) (R Q (some i)-Q.r (some i))
    have hμ:0<μ:=lt_min hr (sub_pos.2 hR)
    have hμR:μ≤R Q (some i)-Q.r (some i):=min_le_right _ _
    change 0<Q.r (some i)+μ/8∧Q.r (some i)<Q.r (some i)+μ/8∧Q.r (some i)+μ/8<R Q (some i)
    refine ⟨?_, ?_, ?_⟩ <;> linarith
theorem tiny_inner_eq (i:ZMod p):tinyR Q (some (phase i))=t Q i+delta Q i/4:=by
  simp [tinyR,t,delta,Rbig,R] <;> ring

def tinyEnd (e:Option (Fin p)):Set (trimmed H Q.L Q.r):=
  Subtype.val ⁻¹' (P e '' GeneralMultibrot.CanonicalQuadCore.S (tinyR Q e))
def tinyMiddle:Set (trimmed H Q.L Q.r):=(⋃e,tinyEnd Q e)ᶜ

theorem tiny_end_subset (e:Option (Fin p)):tinyEnd Q e⊆endSet Q e:=
  preimage_mono (image_mono (S_mono (tiny_bounds Q e).2.2.le))
theorem tiny_end_open (e:Option (Fin p)):IsOpen (tinyEnd Q e):=
  (image_open (H.af e) (isOpen_S _) (S_mono
    (((tiny_bounds Q e).2.2.le.trans (radius_bounds Q e).2.2.le).trans
      ((Q.L.half e).trans (half_le_self (H.pos e).le))))).preimage continuous_subtype_val
theorem tiny_end_disj:Pairwise (Disjoint on tinyEnd Q):=
  fun e f h=>(end_disjoint Q h).mono (tiny_end_subset Q e) (tiny_end_subset Q f)

theorem actual_tiny_middle_compact (Ex:EndExhaustion (U:=U) (K:=K) P h):IsCompact (tinyMiddle Q):=by
  let V:=trimmed H Q.L Q.r
  have he:Subtype.val '' tinyMiddle Q=physicalDomain U K\⋃e,P e '' GeneralMultibrot.CanonicalQuadCore.S (tinyR Q e):=by
    ext z
    constructor
    · rintro ⟨v,hv,rfl⟩
      refine ⟨v.property.1,?_⟩
      intro hz
      obtain ⟨e,he⟩:=mem_iUnion.1 hz
      exact hv (mem_iUnion.2 ⟨e,he⟩)
    · intro hz
      have hV:z∈V:=by
        refine ⟨hz.1,?_⟩
        intro e x hx he
        by_contra! hNot
        exact hz.2 (mem_iUnion.2 ⟨e,x,⟨hx.1,hNot.trans_lt (tiny_bounds Q e).2.1⟩,he⟩)
      refine ⟨⟨z,hV⟩,?_,rfl⟩
      intro h
      obtain ⟨e,he⟩:=mem_iUnion.1 h
      exact hz.2 (mem_iUnion.2 ⟨e,he⟩)
  rw [Subtype.isCompact_iff,he]
  exact actual_compact_individual C H Ex (tinyR Q) (fun e=>(tiny_bounds Q e).1)
    (fun e=>(((tiny_bounds Q e).2.2.le.trans (radius_bounds Q e).2.2.le).trans (Q.L.half e)).trans
      (half_le_self (H.pos e).le))

/-- A proper actual projected homotopy uniformly in the same large
end also lies in its own genuine arbitrarily thinner fixed collar
at sufficiently low sample times. -/
theorem actual_uniform_tiny_low (Ex:EndExhaustion (U:=U) (K:=K) P h)
    {B:unitInterval×J→trimmed H Q.L Q.r}(hp:IsProperMap B)(e:Option (Fin p))
    (hInit:∃r>0,∀t:J,(t:ℝ)<r→B (0,t)∈endSet Q e):
    ∃r>0,∀s:unitInterval,∀t:J,(t:ℝ)<r→B (s,t)∈tinyEnd Q e:=by
  obtain ⟨r,hr,hR⟩:=actual_target_uniform_low Q Ex hp e hInit
  obtain ⟨v,hv,hV⟩:=proper_avoids_core hp (actual_tiny_middle_compact Q Ex)
  refine ⟨min r v,lt_min hr hv,fun s t ht=>?_⟩
  have hBig:B (s,t)∈endSet Q e:=hR s t (ht.trans_le (min_le_left _ _))
  have hT:B (s,t)∈⋃j,tinyEnd Q j:=by
    have hN:=hV s t (Or.inl (ht.trans_le (min_le_right _ _)))
    simpa [tinyMiddle] using hN
  obtain ⟨j,hj⟩:=mem_iUnion.1 hT
  have he:j=e:=by
    by_contra hn
    exact disjoint_left.1 (end_disjoint Q hn) (tiny_end_subset Q j hj) hBig
  exact he ▸ hj

theorem actual_uniform_tiny_high (Ex:EndExhaustion (U:=U) (K:=K) P h)
    {B:unitInterval×J→trimmed H Q.L Q.r}(hp:IsProperMap B)(e:Option (Fin p))
    (hInit:∃r>0,∀t:J,1-r<(t:ℝ)→B (0,t)∈endSet Q e):
    ∃r>0,∀s:unitInterval,∀t:J,1-r<(t:ℝ)→B (s,t)∈tinyEnd Q e:=by
  obtain ⟨r,hr,hR⟩:=actual_target_uniform_high Q Ex hp e hInit
  obtain ⟨v,hv,hV⟩:=proper_avoids_core hp (actual_tiny_middle_compact Q Ex)
  refine ⟨min r v,lt_min hr hv,fun s t ht=>?_⟩
  have htR:1-r<(t:ℝ):=by linarith [min_le_left r v]
  have htV:1-v<(t:ℝ):=by linarith [min_le_right r v]
  have hBig:B (s,t)∈endSet Q e:=hR s t htR
  have hT:B (s,t)∈⋃j,tinyEnd Q j:=by
    have hN:=hV s t (Or.inr htV)
    simpa [tinyMiddle] using hN
  obtain ⟨j,hj⟩:=mem_iUnion.1 hT
  have he:j=e:=by
    by_contra hn
    exact disjoint_left.1 (end_disjoint Q hn) (tiny_end_subset Q j hj) hBig
  exact he ▸ hj
end GeneralMultibrot.ActualPrimitiveTinyEndAtlas
