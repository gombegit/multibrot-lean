/-
Private general-degree Multibrot. Exact marked inverse representative
through actual fine→target universal covering equivalence. Unlike the
vertical-only inverse lemma, this works for every lower-lower
flower-trivial essential class and actual lower-upper nontrivial far
class, with BOTH original source real ideal marks prescribed by
genuine boundary inverse limits. No arbitrary target deck normalization.
-/
module
public import GeneralMultibrot.CanonicalActualInternalGapReplacement

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal
set_option maxHeartbeats 1800000

/-- Genuine inverse proper lifted replacement with exact prescribed
endpoint coordinates. Both endpoint ideal limits come from the actual
reflected peripheral covering or actual nontrivial far transition. -/
theorem actual_proper_inverse_marked_replacement {h k e f e' f' : ℝ}
    {J K J' K' : Set ℝ} {R : ℂ→ℂ}
    (Rd : DifferentiableOn ℂ R (S k)) (Rm : MapsTo R (S k) (S h))
    (α : ProperIdealPath k e f J K) (n : ℤ) {x y : ℂ}
    (hx : x.re∈J'∧x.im=e') (hy : y.re∈K'∧y.im=f')
    (hL : Tendsto R (𝓝[S k] (α.path 0+n)) (𝓝 x))
    (hR : Tendsto R (𝓝[S k] (α.path 1+n)) (𝓝 y)) :
    ∃ β : ProperIdealPath h e' f' J' K',β.path 0=x∧β.path 1=y∧
      ∀ t∈Ioo (0:I) 1,β.path t=R (α.path t+n) := by
  let αP := actualProperPath α
  let g : ℝ→ℂ := fun t=>αP.extend t+n
  have gc : Continuous g := αP.continuous_extend.add continuous_const
  have gm : MapsTo g (Ioo 0 1) (S k) := by
    intro t ht
    change αP.extend t+n∈S k
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact CanonicalIdeal.add_mem (α.interior _ ht) n
  have gc' : ContinuousOn (R∘g) (Ioo 0 1) := Rd.continuousOn.comp gc.continuousOn gm
  have gm' : MapsTo (R∘g) (Ioo 0 1) (S h) := Rm.comp gm
  have gL : Tendsto g (𝓝[>] (0:ℝ)) (𝓝[S k] (α.path 0+n)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have he := (gc.continuousAt (x:=(0:ℝ))).tendsto.mono_left
        (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
      simpa [g,αP,Path.extend_zero] using he
    · have hev : ∀ᶠ t:ℝ in 𝓝[>] 0,t∈Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT one_pos
      exact hev.mono fun _ ht=>gm ht
  have gR : Tendsto g (𝓝[<] (1:ℝ)) (𝓝[S k] (α.path 1+n)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have he := (gc.continuousAt (x:=(1:ℝ))).tendsto.mono_left
        (show 𝓝[<] (1:ℝ)≤𝓝 1 from nhdsWithin_le_nhds)
      simpa [g,αP,Path.extend_one] using he
    · have hev : ∀ᶠ t:ℝ in 𝓝[<] 1,t∈Ioo (0:ℝ) 1 := Ioo_mem_nhdsLT one_pos
      exact hev.mono fun _ ht=>gm ht
  obtain ⟨β,hβ0,hβ1,hβ⟩ := actual_complete_strip_path gc' gm' (hL.comp gL) (hR.comp gR) hx.2 hy.2
  let β' : ProperIdealPath h e' f' J' K' :=
    ⟨β.path,β.interior,⟨hβ0.symm ▸ hx.1,β.start.2⟩,⟨hβ1.symm ▸ hy.1,β.finish.2⟩⟩
  refine ⟨β',hβ0,hβ1,?_⟩
  intro t ht
  change β.path t=_
  rw [hβ t ht]
  change R (αP.extend (t:ℝ)+n)=_
  rw [Path.extend_apply _ t.2]
  rfl

/-- Same-flower essential class: both target endpoints are lower
actual marks. The actual inverse lower boundary map κ transports the
full prescribed source real interval, including all true integer
turns. This yields the genuine marked inverse representative that
the vertical-only inverse-lift lemma did not supply. -/
theorem actual_same_flower_inverse_marked_replacement {h k : ℝ}
    {J K : Set ℝ} {R : ℂ→ℂ}
    (Rd : DifferentiableOn ℂ R (S k)) (Rm : MapsTo R (S k) (S h))
    {κ : ℝ→ℝ} (hκ : StrictMono κ)
    (Rlo : ∀ x : ℝ,Tendsto R (𝓝[S k] (x:ℂ)) (𝓝 (κ x:ℂ)))
    (α : ProperIdealPath k 0 0 J K) (n : ℤ)
    {a b c d : ℝ} (ha : (α.path 0).re+(n:ℝ)∈Ioo a b)
    (hb : (α.path 1).re+(n:ℝ)∈Ioo c d) :
    ∃ β : ProperIdealPath h 0 0 (Ioo (κ a) (κ b)) (Ioo (κ c) (κ d)),
      (β.path 0).re=κ ((α.path 0).re+(n:ℝ))∧
      (β.path 1).re=κ ((α.path 1).re+(n:ℝ))∧
      ∀ t∈Ioo (0:I) 1,β.path t=R (α.path t+n) := by
  let x := (α.path 0).re+(n:ℝ)
  let y := (α.path 1).re+(n:ℝ)
  have hαx : α.path 0+n=(x:ℂ) := by apply Complex.ext <;> simp [x,α.start.2]
  have hαy : α.path 1+n=(y:ℂ) := by apply Complex.ext <;> simp [y,α.finish.2]
  obtain ⟨β,hβ0,hβ1,hβ⟩ := actual_proper_inverse_marked_replacement Rd Rm α n
    (x:=(κ x:ℂ)) (y:=(κ y:ℂ))
    (e':=0) (f':=0) (J':=Ioo (κ a) (κ b)) (K':=Ioo (κ c) (κ d))
    ⟨⟨hκ ha.1,hκ ha.2⟩,by simp⟩ ⟨⟨hκ hb.1,hκ hb.2⟩,by simp⟩
    (hαx.symm ▸ Rlo x) (hαy.symm ▸ Rlo y)
  exact ⟨β,by simp [hβ0,x],by simp [hβ1,y],hβ⟩

end GeneralMultibrot.CanonicalFullContinuum
