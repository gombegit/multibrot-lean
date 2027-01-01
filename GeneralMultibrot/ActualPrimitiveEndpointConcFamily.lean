/-
Reconstructed from degree-neutral pinned Kurik AmpFinal source
(1927e00ddc59, Apache-2.0, original attribution in PROVENANCE).
The actual endpoint movement condition suffices even if a trivial
piece ends entirely in the newly filled union. Not yet rechecked
because the central source Conc dependency cone is pending.
-/
module
public import GeneralMultibrot.PrimitiveKahnSourcePaths
public import GeneralMultibrot.ActualPrimitiveConcJoinClass
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function unitInterval
open GeneralMultibrot.PrimitiveKahnSource
open GeneralMultibrot.ActualPrimitiveConcJoinClass
namespace GeneralMultibrot.ActualPrimitiveEndpointConcFamily
set_option maxHeartbeats 4500000
variable {S:Type*}[TopologicalSpace S]
/-- A concatenation follows moving endpoints even when a path ends wholly inside a newly filled disk. Only the exact endpoint conditions are needed in the source proof. -/
lemma actual_endpoint_conc_family {J F₁ : Set S} (hJ : IsClosed J) (hJ' : IsClosed (F₁ \ J)) :
    ∀ (Hs : List C(I × I, S)), (∀ H ∈ Hs, ∀ s, (H.curry s) 0∈F₁∧(H.curry s) 1∈F₁) → ∀ b,
      Conc J (Hs.map fun H => H.curry 0) b →
      ∃ K : C(I × I, S), K.curry 0 = b ∧ ∀ s, Conc J (Hs.map fun H => H.curry s) (K.curry s) := by
  have hstay : ∀ g : C(I, S), (∀ s, g s ∈ F₁) → g 0 ∈ J → ∀ s, g s ∈ J := fun g hg h0 s =>
    stay hJ hJ' disjoint_sdiff_right (range_pre g)
      (by rintro _ ⟨t, rfl⟩; by_cases h : g t ∈ J; exacts [Or.inl h, Or.inr ⟨hg t, h⟩])
      ⟨g 0, ⟨0, rfl⟩, h0⟩ ⟨s, rfl⟩
  intro Hs
  induction Hs with
  | nil => intro _ b h; exact absurd rfl h.ne_nil
  | cons H Hs ih =>
    intro hP b hb
    rw [List.map_cons] at hb
    generalize hLe : (Hs.map fun H => H.curry 0) = L at hb
    generalize hae : H.curry 0 = a at hb
    cases hb with
    | single =>
      have : Hs = [] := by simpa using hLe
      subst this
      exact ⟨H, hae, fun s => .single _⟩
    | cons _ e b' _ h1 h2 he hb' =>
      subst hLe; subst hae
      obtain ⟨K, hK0, hK⟩ := ih (fun H' h => hP H' (by simp [h])) b' hb'
      have hstart : ∀ s, K.curry s 0 ∈ F₁ := by
        intro s
        have := hK s
        generalize hL : (Hs.map fun H => H.curry s) = L at this
        have hLP : ∀ x ∈ L, x 0∈F₁∧x 1∈F₁ := by
          rw [← hL]; intro x hx
          obtain ⟨H', h1, rfl⟩ := List.mem_map.1 hx
          exact hP H' (by simp [h1]) s
        generalize K.curry s = k at this ⊢
        cases this with
        | single => exact (hLP _ (by simp)).1
        | cons a e b L h1 h2 => rw [glue_zero]; exact (hLP a (by simp)).1
      let u : C(I, S) := ⟨fun s => H (s, 1), by fun_prop⟩
      let v : C(I, S) := ⟨fun s => K (s, 0), by fun_prop⟩
      have hu0 : u 0 = e 0 := h1
      have hv0 : v 0 = e 1 := by rw [h2, ← hK0]; rfl
      have hu : ∀ s, u s ∈ J := hstay u (fun s => (hP H (by simp) s).2) (hu0 ▸ he 0)
      have hv : ∀ s, v s ∈ J := hstay v hstart (hv0 ▸ he 1)
      obtain ⟨E, hE0, hE1, hE2, hE3⟩ := join_family u v e hu0 hv0
      have e1 : ∀ s, H.curry s 1 = E.curry s 0 := fun s => (hE1 s).symm
      have e2 : ∀ s, E.curry s 1 = K.curry s 0 := fun s => hE2 s
      have hc := g3_cont (Y := I) H.continuous E.continuous K.continuous e1 e2
      refine ⟨⟨fun z => g3 (H.curry z.1) (E.curry z.1) (K.curry z.1) (3 * (z.2:ℝ) - 1),
        hc.comp (f := fun z : I × I => (z.1, 3 * (z.2:ℝ) - 1)) (by fun_prop)⟩, ?_, fun s => ?_⟩
      · have hE0' : E.curry 0 = e := ContinuousMap.ext hE0
        subst hK0; subst hE0'; rfl
      · exact .cons (H.curry s) (E.curry s) (K.curry s) _ (e1 s) (e2 s) (fun t => hE3 J hu hv he _) (hK s)


/-- Weak interior form of Conc.interior. A piece may be entirely in
the younger filled hole; only its actual avoidance of the old holes
is relevant. -/
theorem actual_conc_interior_weak {J F:Set S} (hJ:Disjoint J F)
    {L:List C(I,S)}{b:C(I,S)}(h:Conc J L b)
    (hL:∀a∈L,∀t,t≠0→t≠1→a t∉F):
    ∀t,t≠0→t≠1→b t∉F:=by
  induction h with
  | single a=>exact hL _ (by simp)
  | cons a e b L h1 h2 he hb ih=>
    intro t h0 h1'
    have ih':=ih (fun x hx=>hL x (by simp [hx]))
    have hJ':∀u,e u∉F:=fun u h=>disjoint_left.1 hJ (he u) h
    rcases glue_cases h1 h2 t with ⟨u,h,hu⟩|⟨u,h⟩|⟨u,h,hu⟩ <;> rw [h]
    · by_cases hu1:u=1
      · rw [hu1,h1];exact hJ' 0
      · exact hL a (by simp) u (hu h0) hu1
    · exact hJ' u
    · by_cases hu0:u=0
      · rw [hu0,←h2];exact hJ' 1
      · exact ih' u hu0 (hu h1')

/-- Actual moving Conc with only older properness throughout. This
is the exact interface needed both for trivial collapse and for
moving raw stubs before the final finer-disk Conc is selected. -/
theorem actual_older_proper_conc_family {J F:Set S}(hJ:IsClosed J)(hF:IsClosed F)
    (hd:Disjoint J F)(Hs:List C(I×I,S))
    (hEnds:∀H∈Hs,∀s,(H.curry s) 0∈J∪F∧(H.curry s) 1∈J∪F)
    (hInt:∀H∈Hs,∀s t,t≠0→t≠1→H (s,t)∉F)
    (b:C(I,S))(hb:Conc J (Hs.map fun H=>H.curry 0) b)(hPr:Proper F b):
    ∃K:C(I×I,S),K.curry 0=b∧(∀s,Conc J (Hs.map fun H=>H.curry s) (K.curry s))∧
      ∀s,Proper F (K.curry s):=by
  have hJF:(J∪F)\J=F:=by rw [union_sdiff_left];exact hd.symm.sdiff_eq_left
  obtain ⟨K,h0,hKs⟩:=actual_endpoint_conc_family (F₁:=J∪F) hJ (hJF.symm ▸ hF) Hs hEnds b hb
  have key:{L:List C(I,S)}→{b:C(I,S)}→Conc J L b→(∀x∈L,x 0∈J∪F∧x 1∈J∪F)→
      b 0∈J∪F∧b 1∈J∪F:=by
    intro L b H hP
    induction H with
    | single a=>exact hP _ (by simp)
    | cons a e b L h1 h2 he hb ih=>
      rw [glue_zero,glue_one]
      exact ⟨(hP _ (by simp)).1,(ih (fun x hx=>hP x (by simp [hx]))).2⟩
  have hEnd(s:I):K.curry s 0∈J∪F∧K.curry s 1∈J∪F:=by
    apply key (hKs s)
    intro a ha
    obtain ⟨L,hL,rfl⟩:=List.mem_map.1 ha
    exact hEnds L hL s
  have hstay:∀g:C(I,S),(∀s,g s∈J∪F) → (g 0∈F) → ∀s,g s∈F:=fun g hg h0 s=>
    stay hF hJ hd.symm (range_pre g)
      (by rintro _ ⟨t,rfl⟩;exact (hg t).symm)
      ⟨g 0,mem_range_self _,h0⟩ (mem_range_self _)
  refine ⟨K,h0,hKs,fun s=>?_⟩
  let hA:C(I,S):=⟨fun s=>K (s,0),K.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let hB:C(I,S):=⟨fun s=>K (s,1),K.continuous.comp (continuous_id.prodMk continuous_const)⟩
  refine ⟨hstay hA (fun s=>(hEnd s).1) (by change K.curry 0 0∈F;rw [h0];exact hPr.1) s,
    hstay hB (fun s=>(hEnd s).2) (by change K.curry 0 1∈F;rw [h0];exact hPr.2.1) s,?_⟩
  apply actual_conc_interior_weak hd (hKs s)
  intro a ha t ht ht'
  obtain ⟨H,hH,rfl⟩:=List.mem_map.1 ha
  exact hInt H hH s t ht ht'
end GeneralMultibrot.ActualPrimitiveEndpointConcFamily
