/-
Private general-degree Multibrot. Every actual analytic vertical leaf
in a chosen canonical quadrilateral gives a genuine continuous
proper IDEAL path in its source strip. Only the proven one-sided
quadrilateral limits are used; physical Julia boundary limits are
not asserted. This connects the measured canonical family to
genuine covering path-lifts and exact peripheral S4 counts.
-/
module
public import GeneralMultibrot.CanonicalMeasuredFamily
public import GeneralMultibrot.CanonicalProperIdealSlides

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
noncomputable section
namespace GeneralMultibrot.CanonicalActualRecProperIdealPath
set_option maxHeartbeats 1500000

/-- Extend one genuinely continuous open-interval path by its two
proven one-sided finite limits. -/
theorem actual_closed_ideal_leaf {g:ℝ→ℂ}{p q:ℂ}
    (hc:ContinuousOn g (Ioo 0 1))(hp:Tendsto g (𝓝[>] (0:ℝ)) (𝓝 p))
    (hq:Tendsto g (𝓝[<] (1:ℝ)) (𝓝 q)):
    ∃γ:C(I,ℂ),γ 0=p∧γ 1=q∧∀t∈Ioo (0:I) 1,γ t=g t.val:=by
  let f:ℝ→ℂ:=fun t=>if t=0 then p else if t=1 then q else g t
  have hF0:f 0=p:=by simp [f]
  have hF1:f 1=q:=by norm_num [f]
  have hEq:∀t∈Ioo (0:ℝ) 1,f t=g t:=fun t ht=>by simp [f,ne_of_gt ht.1,ne_of_lt ht.2]
  have hPL:Tendsto f (𝓝[>] (0:ℝ)) (𝓝 p):=hp.congr' (by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht using (hEq t ht).symm)
  have hQL:Tendsto f (𝓝[<] (1:ℝ)) (𝓝 q):=hq.congr' (by
    filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht using (hEq t ht).symm)
  have hf:ContinuousOn f (Icc 0 1):=by
    intro t ht
    by_cases h0:t=0
    · subst t
      have eq:Icc (0:ℝ) 1=insert 0 (Ioc 0 1):=by
        ext z;constructor
        · intro hz;rcases hz.1.eq_or_lt with he|he
          · exact mem_insert_iff.mpr (Or.inl he.symm)
          · exact mem_insert_of_mem _ ⟨he,hz.2⟩
        · intro hz;rcases mem_insert_iff.mp hz with rfl|hz
          · norm_num
          · exact ⟨hz.1.le,hz.2⟩
      rw [eq,continuousWithinAt_insert_self,ContinuousWithinAt,hF0]
      exact hPL.mono_left (nhdsWithin_mono _ Ioc_subset_Ioi_self)
    · by_cases h1:t=1
      · subst t
        have eq:Icc (0:ℝ) 1=insert 1 (Ico 0 1):=by
          ext z;constructor
          · intro hz;rcases hz.2.eq_or_lt with he|he
            · exact mem_insert_iff.mpr (Or.inl he)
            · exact mem_insert_of_mem _ ⟨hz.1,he⟩
          · intro hz;rcases mem_insert_iff.mp hz with rfl|hz
            · norm_num
            · exact ⟨hz.1,hz.2.le⟩
        rw [eq,continuousWithinAt_insert_self,ContinuousWithinAt,hF1]
        exact hQL.mono_left (nhdsWithin_mono _ Ico_subset_Iio_self)
      · have ht':t∈Ioo (0:ℝ) 1:=⟨lt_of_le_of_ne ht.1 (fun e=>h0 e.symm),lt_of_le_of_ne ht.2 h1⟩
        have hfc:ContinuousAt f t:=(isOpen_Ioo.continuousOn_iff.mp (hc.congr hEq)) ht'
        exact hfc.continuousWithinAt
  refine ⟨⟨fun t:I=>f t.val,hf.comp_continuous continuous_subtype_val fun t=>t.2⟩,hF0,hF1,?_⟩
  intro t ht
  exact hEq _ ht

/-- The true canonical quadrilateral provides a proper ideal
strip path with full bottom real line and exact far marked interval. -/
theorem actual_rec_leaf_proper_ideal {ι:Type*}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    {a:Arc P h}(R:Rec a){x:ℝ}(hx:x∈Ioo 0 R.W):
    ∃α:ProperIdealPath (h a.e) 0 (h a.e) univ a.J,
      ∀t:I,t∈Ioo (0:I) 1→α.path t=R.Φ ((x:ℂ)+(t.val:ℂ)*Complex.I):=by
  let z:ℝ→ℂ:=fun y=>(x:ℂ)+(y:ℂ)*Complex.I
  have hm:MapsTo z (Ioo 0 1) (Bx R.W):=fun t ht=>CanonicalQuadCore.bx_pt hx ht
  have hc:ContinuousOn (R.Φ∘z) (Ioo 0 1):=R.q.d.continuousOn.comp (by fun_prop) hm
  obtain ⟨u,hu⟩:=R.q.start x hx
  obtain ⟨v,hv,hvL⟩:=R.q.fin x hx
  obtain ⟨γ,h0,h1,hγ⟩:=actual_closed_ideal_leaf hc hu hvL
  let α:ProperIdealPath (h a.e) 0 (h a.e) univ a.J:=
    ⟨γ,fun t ht=>by rw [hγ t ht];exact R.q.m (hm ht),by rw [h0];simp,by
      rw [h1,R.J_eq];simpa using hv⟩
  exact ⟨α,hγ⟩

end GeneralMultibrot.CanonicalActualRecProperIdealPath
