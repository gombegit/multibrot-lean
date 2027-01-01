/-
Private general-degree Multibrot. The sheet index j of the actual
periodic lift shifts the chosen target inner lift by exactly j, not
the target outer end. Its actual far interval and the source far
endpoint limit then refine the genuine inverse proper path back to
the correct Arc class (rather than all points of the upper line).
-/
module
public import GeneralMultibrot.CanonicalActualCoverFarClass

@[expose] public section
open Set Filter Topology Metric Function Complex unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal
set_option maxHeartbeats 1800000

/-- Translate the actual chosen source coordinate of a fixed
oriented target Arc by one specified integer deck. The true far
interval translates with exactly the same deck offset. -/
theorem actual_arc_inner_deck_translate {ι : Type*} {Y : Set ℂ} {N : ι→Filter ℂ}
    {P : ι→ℂ→ℂ} {h : ι→ℝ} (H : Sys Y N P h) (a : Arc P h) (j : ℤ) :
    ∃ b : Arc P h,b.e=a.e∧b.f=a.f∧
      (∀ z∈S (h a.e),b.T z=a.T (z+(-j:ℤ)))∧
      (∀ x∈a.J,x+(j:ℝ)∈b.J) := by
  let L := (lift_shift (H.af a.e) (-j)).trans a.L
  have hN : Nt (h a.e) (h a.f) (a.T∘fun z=>z+(-j:ℤ)) := by
    intro z hz
    exact a.N _ (CanonicalIdeal.add_mem hz (-j))
  let b : Arc P h := ⟨a.e,a.f,_,_,L,hN⟩
  refine ⟨b,rfl,rfl,fun _ _=>rfl,?_⟩
  intro x hx
  obtain ⟨z,hz,hzT,hzre⟩ := hx
  refine ⟨z+(j:ℂ),CanonicalIdeal.add_mem hz j,?_,?_⟩
  · change a.T ((z+(j:ℂ))+(-j:ℤ))∈S (h a.f/2)
    push_cast
    rw [show z+(j:ℂ)+(-(j:ℂ))=z by ring]
    exact hzT
  · simpa [hzre]

/-- The true upper endpoint of any actual inverse proper lift equals
the marked source far point obtained from the upper inverse limit.
Continuity of the completed ideal path and uniqueness of its proper
one-sided limit, not physical boundary local connectivity, proves it. -/
theorem actual_inverse_proper_upper_mark {h k : ℝ} {J K : Set ℝ}
    {R : ℂ→ℂ} (α : ProperIdealPath k 0 k J K)
    (β : ProperIdealPath h 0 h univ univ) (j : ℤ)
    (hβ : ∀ t∈Ioo (0:I) 1,β.path t=R (α.path t+j))
    {y : ℝ}
    (hR : Tendsto R (𝓝[S k] ((((α.path 1).re+(j:ℝ):ℝ):ℂ)+k*Complex.I))
      (𝓝 ((y:ℂ)+h*Complex.I))) :
    β.path 1=(y:ℂ)+h*Complex.I := by
  let a : Path (α.path 0) (α.path 1) := ⟨α.path,rfl,rfl⟩
  let b : Path (β.path 0) (β.path 1) := ⟨β.path,rfl,rfl⟩
  have hx : α.path 1+(j:ℂ)=(((α.path 1).re+(j:ℝ):ℝ):ℂ)+k*Complex.I := by
    apply Complex.ext
    · simp
    · simp [α.finish.2]
  have hc : Continuous (fun t:ℝ=>a.extend t+j) := a.continuous_extend.add continuous_const
  have ha : Tendsto (fun t:ℝ=>a.extend t+j) (𝓝[<] (1:ℝ))
      (𝓝[S k] ((((α.path 1).re+(j:ℝ):ℝ):ℂ)+k*Complex.I)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have h := hc.continuousAt (x:=(1:ℝ)) |>.tendsto
      simpa [a,hx] using h.mono_left (show 𝓝[<] (1:ℝ)≤𝓝 (1:ℝ) from nhdsWithin_le_nhds)
    · filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t ht
      rw [a.extend_apply ⟨ht.1.le,ht.2.le⟩]
      exact CanonicalIdeal.add_mem (α.interior _ ht) j
  have hlim : Tendsto b.extend (𝓝[<] (1:ℝ)) (𝓝 ((y:ℂ)+h*Complex.I)) := by
    refine (hR.comp ha).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t ht
    change R (a.extend t+j)=b.extend t
    rw [a.extend_apply ⟨ht.1.le,ht.2.le⟩,b.extend_apply ⟨ht.1.le,ht.2.le⟩]
    exact (hβ _ ht).symm
  have hb : Tendsto b.extend (𝓝[<] (1:ℝ)) (𝓝 (β.path 1)) := by
    simpa [b] using b.continuous_extend.continuousAt.tendsto.mono_left
      (show 𝓝[<] (1:ℝ)≤𝓝 (1:ℝ) from nhdsWithin_le_nhds)
  exact tendsto_nhds_unique hb hlim

/-- The completed inverse proper lift, with its actual lower start
and exact original physical interior, has the genuine source far
interval. No choice of endpoint reparametrization is involved. -/
theorem actual_proper_lift_marked_far {h k : ℝ} {J K L : Set ℝ}
    {R : ℂ→ℂ} (α : ProperIdealPath k 0 k J K)
    (β : ProperIdealPath h 0 h univ univ) (j : ℤ)
    (hβ : ∀ t∈Ioo (0:I) 1,β.path t=R (α.path t+j))
    (hR : ∀ x∈K,∃ y∈L,Tendsto R (𝓝[S k] (((x+(j:ℝ):ℝ):ℂ)+k*Complex.I))
      (𝓝 ((y:ℂ)+h*Complex.I))) :
    ∃ β' : ProperIdealPath h 0 h univ L,β'.path=β.path := by
  obtain ⟨y,hy,hR⟩ := hR _ α.finish.1
  have he := actual_inverse_proper_upper_mark α β j hβ hR
  exact ⟨⟨β.path,β.interior,β.start,by rw [he];simp [hy]⟩,rfl⟩

end GeneralMultibrot.CanonicalFullContinuum
