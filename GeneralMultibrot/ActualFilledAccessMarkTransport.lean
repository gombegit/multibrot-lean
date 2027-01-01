/-
Private all-degree Multibrot. Ordinary physical access identity at the
AL5.1.3 filled inclusion. The actual holomorphic map agrees between the
two sewn cap coordinates on a genuine whole physical neighborhood. The
actual lifted real boundary map therefore carries each marked PHYSICAL
RAY ACCESS (not merely its potentially multiply accessible landing
point) to the corresponding target ordinary unit phase.
-/
module
public import GeneralMultibrot.ActualFilledEndDataCore
public import GeneralMultibrot.CanonicalActualMarkRayCoverTransport
public import GeneralMultibrot.CanonicalCrossSurfaceFarMarking
public import GeneralMultibrot.CanonicalLandedArcMark

@[expose] public section
open Set Filter Topology Complex Function Metric
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualFilledEndData
noncomputable section
namespace GeneralMultibrot.ActualFilledAccessMarkTransport

/-- The same physical ray tail in two actual sewn caps has exactly
the ordinary target phase determined by the degree-one marked lift.
An independently chosen physical ordinary ray phase is therefore
identified even when two rays land at the same physical cusp. -/
theorem actual_filled_access_mark {Y₀ Y₀' K₀ K₀' C O X:Set ℂ}
    (A:FilledEnd Y₀ K₀)(B:FilledEnd Y₀' K₀') {P Q J θ θ' φ φ':ℂ→ℂ}{h k:ℝ}{N:Filter ℂ}
    (R:ReflectedOrdinaryEnd θ P h)(R':ReflectedOrdinaryEnd θ' Q k)
    (E:ExteriorPair (A.H '' C) φ θ)(E':ExteriorPair (B.H '' C) φ' θ')
    (hX:X⊆(A.H '' C)ᶜ)(F:AF X N P h)(T:EndTransport P Q J h k)
    (Jid:∀z∈O,J (A.H z)=B.H z)(x:ℝ){γ:ℝ→ℂ}{q':ℂ}
    (hγ:∀ᶠ t in 𝓝[>] (0:ℝ),γ t∈O∧A.H (γ t)∈X)
    (hSource:Tendsto (θ∘A.H∘γ) (𝓝[>] 0) (𝓝 (R.axisPhase x)))
    (hTarget:Tendsto (θ'∘B.H∘γ) (𝓝[>] 0) (𝓝 q')):
    q'=R'.axisPhase (T.k x):=by
  have hJ:Tendsto (θ'∘J∘(A.H∘γ)) (𝓝[>] 0) (𝓝 q'):=by
    refine hTarget.congr' ?_
    filter_upwards [hγ] with t ht
    change θ' (B.H (γ t))=θ' (J (A.H (γ t)))
    rw [Jid _ ht.1]
  exact actual_ray_intrinsic_mark_cover_transport (Y':=X) E E' hX F R R' T.m T.c T.low x
    (hγ.mono fun _ ht=>ht.2) hSource hJ

/-- Independently chosen real target-deck labels differ from the true
filled transition only by an integer, *not* by an unspecified choice
among the possible accesses to the same landing point. -/
theorem actual_filled_access_mark_deck {Y₀ Y₀' K₀ K₀' C O X:Set ℂ}
    (A:FilledEnd Y₀ K₀)(B:FilledEnd Y₀' K₀') {P Q J θ θ' φ φ':ℂ→ℂ}{h k:ℝ}{N:Filter ℂ}
    (R:ReflectedOrdinaryEnd θ P h)(R':ReflectedOrdinaryEnd θ' Q k)
    (E:ExteriorPair (A.H '' C) φ θ)(E':ExteriorPair (B.H '' C) φ' θ')
    (hX:X⊆(A.H '' C)ᶜ)(F:AF X N P h)(T:EndTransport P Q J h k)
    (Jid:∀z∈O,J (A.H z)=B.H z)(x y:ℝ){γ:ℝ→ℂ}
    (hγ:∀ᶠ t in 𝓝[>] (0:ℝ),γ t∈O∧A.H (γ t)∈X)
    (hSource:Tendsto (θ∘A.H∘γ) (𝓝[>] 0) (𝓝 (R.axisPhase x)))
    (hTarget:Tendsto (θ'∘B.H∘γ) (𝓝[>] 0) (𝓝 (R'.axisPhase y))):
    ∃ n:ℤ,T.k x=y+n:=
  R'.axisPhase_fibers.mp (actual_filled_access_mark A B R R' E E' hX F T Jid x hγ hSource hTarget)

/-- All intermediate physical mark labels are then the unique labels
within the same fundamental target interval. This gives the true
side-interval lift rather than a collection of independent deck
choices. -/
theorem actual_marked_side_label_unique {P Q J θ':ℂ→ℂ}{h k:ℝ}
    (R':ReflectedOrdinaryEnd θ' Q k)(T:EndTransport P Q J h k)
    {a b x y:ℝ}(hx:a<x)(hxb:x<b)(hb:b≤a+1)
    (hy:T.k a<y)(hy':y<T.k a+1)(hPhase:R'.axisPhase y=R'.axisPhase (T.k x)):
    T.k x=y:=by
  obtain ⟨n,hn⟩:=R'.axisPhase_fibers.mp hPhase
  have hxL:T.k a<T.k x:=T.km hx
  have hxU:T.k x<T.k a+1:=by
    rw [←T.kp a]
    exact T.km (hxb.trans_le hb)
  have hN1:(-1:ℝ)<n:=by linarith
  have hN2:(n:ℝ)<1:=by linarith
  have hn1:(-1:ℤ)<n:=by exact_mod_cast hN1
  have hn2:n<1:=by exact_mod_cast hN2
  have hn0:n=0:=by omega
  simpa [hn0] using hn

/-- The real boundary map has the full integer shift law. -/
lemma real_boundary_int_shift {P Q J:ℂ→ℂ}{h k:ℝ}(T:EndTransport P Q J h k)
    (x:ℝ)(n:ℤ):T.k (x+n)=T.k x+n:=by
  induction n using Int.induction_on with
  | zero=>simp
  | succ n ih=>
    push_cast at ih ⊢
    rw [show x+((n:ℝ)+1)=x+(n:ℝ)+1 by ring,T.kp,ih]
    ring
  | pred n ih=>
    have he:=T.kp (x+(-n-1:ℤ))
    push_cast at he ih ⊢
    rw [show x+(-(n:ℝ)-1)+1=x+(-(n:ℝ)) by ring,ih] at he
    linarith

/-- When all designated marks arise from the SAME list of physical
ray tails, no extra marks appear in either filled surface. In both
surfaces the actual lifted mark set is the full inverse image of the
other under this one common real boundary transition. -/
theorem actual_filled_common_access_marks_iff {ι:Type*}{Y₀ Y₀' K₀ K₀' C O X:Set ℂ}
    (A:FilledEnd Y₀ K₀)(B:FilledEnd Y₀' K₀') {P Q J θ θ' φ φ':ℂ→ℂ}{h k:ℝ}{N:Filter ℂ}
    (R:ReflectedOrdinaryEnd θ P h)(R':ReflectedOrdinaryEnd θ' Q k)
    (E:ExteriorPair (A.H '' C) φ θ)(E':ExteriorPair (B.H '' C) φ' θ')
    (hX:X⊆(A.H '' C)ᶜ)(F:AF X N P h)(T:EndTransport P Q J h k)
    (Jid:∀z∈O,J (A.H z)=B.H z)(γ:ι→ℝ→ℂ)(q q':ι→ℂ)
    (hγ:∀i,∀ᶠ t in 𝓝[>] (0:ℝ),γ i t∈O∧A.H (γ i t)∈X)
    (hUnit:∀i,‖q i‖=1)
    (hSource:∀i,Tendsto (θ∘A.H∘γ i) (𝓝[>] 0) (𝓝 (q i)))
    (hTarget:∀i,Tendsto (θ'∘B.H∘γ i) (𝓝[>] 0) (𝓝 (q' i))):
    ∀x:ℝ,(∃ i,q i=R.axisPhase x)↔∃i,q' i=R'.axisPhase (T.k x):=by
  have hMap(i:ι)(x:ℝ)(hx:q i=R.axisPhase x):q' i=R'.axisPhase (T.k x):=
    actual_filled_access_mark A B R R' E E' hX F T Jid x (hγ i) (hx ▸ hSource i) (hTarget i)
  intro x
  constructor
  · rintro ⟨i,hi⟩;exact ⟨i,hMap i x hi⟩
  · rintro ⟨i,hi⟩
    obtain ⟨a,ha⟩:=R.axisPhase_onto_sphere (hUnit i)
    obtain ⟨n,hn⟩:=R'.axisPhase_fibers.mp ((hMap i a ha.symm).symm.trans hi)
    have hx:x=a+n:=T.km.injective (hn.trans (real_boundary_int_shift T a n).symm)
    exact ⟨i,by rw [hx,R.axisPhase_period,ha]⟩

/-- For every genuine physical completed access curve at the common
compact hole, both ordinary unit limits EXIST in the independent sewn
coordinates. This follows from the landed-arc direction theorem, not
from local connectivity or an extension of the conformal map. The
actual source/target mark sets therefore have exact full equivalence. -/
theorem actual_filled_common_landed_marks {ι:Type*}{Y₀ Y₀' K₀ K₀' C O X:Set ℂ}
    (A:FilledEnd Y₀ K₀)(B:FilledEnd Y₀' K₀') {P Q J θ θ' φ φ':ℂ→ℂ}{h k:ℝ}{N:Filter ℂ}
    (R:ReflectedOrdinaryEnd θ P h)(R':ReflectedOrdinaryEnd θ' Q k)
    (E:ExteriorPair (A.H '' C) φ θ)(E':ExteriorPair (B.H '' C) φ' θ')
    (hC:IsCompact C)(hX:X⊆(A.H '' C)ᶜ)(F:AF X N P h)(T:EndTransport P Q J h k)
    (Jid:∀z∈O,J (A.H z)=B.H z)(γ:ι→ℝ→ℂ)
    (hγc:∀i,Continuous (γ i))(hγ0:∀i,γ i 0∈C)
    (hγout:∀i,∀t∈Ioc (0:ℝ) 1,γ i t∈Cᶜ)
    (hγ:∀i,∀ᶠ t in 𝓝[>] (0:ℝ),γ i t∈O∧A.H (γ i t)∈X):
    ∃ q q':ι→ℂ,(∀i,‖q i‖=1)∧(∀i,‖q' i‖=1)∧
      (∀i,Tendsto (θ∘A.H∘γ i) (𝓝[>] 0) (𝓝 (q i)))∧
      (∀i,Tendsto (θ'∘B.H∘γ i) (𝓝[>] 0) (𝓝 (q' i)))∧
      ∀x:ℝ,(∃ i,q i=R.axisPhase x)↔∃i,q' i=R'.axisPhase (T.k x):=by
  have key (H:ℂ≃ₜℂ) {φ θ:ℂ→ℂ}(EH:ExteriorPair (H '' C) φ θ)(i:ι):
      ∃ u:ℂ,‖u‖=1∧Tendsto (θ∘H∘γ i) (𝓝[>] 0) (𝓝 u):=by
    have hOut:∀ t∈Ioc (0:ℝ) 1,(H∘γ i) t∈(H '' C)ᶜ:=by
      intro t ht
      rintro ⟨v,hv,he⟩
      exact hγout i t ht (H.injective he ▸ hv)
    obtain ⟨u,hu,hLim,_⟩:=actual_landed_arc_direction EH (hC.image H.continuous)
      (H.continuous.comp (hγc i)) (mem_image_of_mem H (hγ0 i)) hOut
    exact ⟨u,hu,hLim⟩
  choose q hq hqLim using key A.H E
  choose q' hq' hq'Lim using key B.H E'
  exact ⟨q,q',hq,hq',hqLim,hq'Lim,actual_filled_common_access_marks_iff A B R R' E E' hX F T Jid γ q q' hγ hq hqLim hq'Lim⟩

/-- Abstract exact consecutive access interval from the true common
mark set equivalence. -/
theorem actual_filled_consecutive_access_interval {P Q J:ℂ→ℂ}{h k:ℝ}
    (T:EndTransport P Q J h k){M M':Set ℝ}
    (hMarks:∀x:ℝ,x∈M↔T.k x∈M') {a b:ℝ}(hab:a<b)(ha:a∈M)(hb:b∈M)
    (hGap:Disjoint (Ioo a b) M):T.k a<T.k b∧T.k a∈M'∧T.k b∈M'∧
      Disjoint (Ioo (T.k a) (T.k b)) M'∧T.k '' Ioo a b=Ioo (T.k a) (T.k b):=by
  have hEq:=T.kc.image_Ioo_of_strictMono (a:=a) (b:=b) T.km
  refine ⟨T.km hab,(hMarks a).mp ha,(hMarks b).mp hb,?_,hEq⟩
  rw [←hEq,disjoint_left]
  rintro z ⟨w,hw,rfl⟩ hz
  exact disjoint_left.mp hGap hw ((hMarks w).mpr hz)

/-- A single real lifted map acts on both true side intervals of a
marked circle. No endpoint can cross the next deck translate, and
continuity gives all intervening labels, not merely a pair of marks. -/
theorem actual_marked_side_intervals {P Q J:ℂ→ℂ}{h k:ℝ}
    (T:EndTransport P Q J h k){a b:ℝ}(hab:a<b)(hb:b<a+1):
    T.k a<T.k b∧T.k b<T.k a+1∧
      T.k '' Ioo a b=Ioo (T.k a) (T.k b)∧
      T.k '' Ioo b (a+1)=Ioo (T.k b) (T.k a+1):=by
  refine ⟨T.km hab,by rw [←T.kp a];exact T.km hb,T.kc.image_Ioo_of_strictMono T.km,?_⟩
  rw [T.kc.image_Ioo_of_strictMono T.km,T.kp a]

end GeneralMultibrot.ActualFilledAccessMarkTransport
