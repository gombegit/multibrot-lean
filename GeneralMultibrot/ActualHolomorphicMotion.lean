/- Degree-free source by Kaarel Kurik, mandelbrot-mlc, Apache-2.0.
Pinned commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296; SlodE and Transport Motion interface. -/
module
public import GeneralMultibrot.SlodkowskiD

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex
namespace GeneralMultibrot.Slod

structure Motion where
  H : ℂ → ℂ ≃ₜ ℂ
  start : ∀ z, H 0 z = z
  hol : ∀ z, DifferentiableOn ℂ (fun s => H s z) (ball 0 1)
  cont : ContinuousOn (fun p : ℂ × ℂ => H p.1 p.2) (ball 0 1 ×ˢ univ)
  cont_symm : ContinuousOn (fun p : ℂ × ℂ => (H p.1).symm p.2) (ball 0 1 ×ˢ univ)

variable {A : Set ℂ} {m : ℂ → ℂ → ℂ}

/-- Słodkowski's theorem with the time maps as homeomorphisms -/
theorem exists_motion (h : IsMot A m) : ∃ M : Motion, ∀ s ∈ ball (0 : ℂ) 1, ∀ a ∈ A, M.H s a = m s a := by
  let hS := GeneralMultibrot.ElementarySchottkyConsequences.schottky
  obtain ⟨M, hM, hMs, hMe⟩ := slodkowski hS h
  choose! n hn using hMs
  have hc := hM.continuousOn hS
  have hci := hM.continuousOn_inv hS hn
  have hslice : ∀ {F : ℂ → ℂ → ℂ}, ContinuousOn (fun p : ℂ × ℂ => F p.1 p.2) (ball 0 1 ×ˢ univ) → ∀ s ∈ ball (0 : ℂ) 1, Continuous (F s) := fun hF s hs => by
    rw [← continuousOn_univ]
    exact hF.comp (f := fun z : ℂ => (s, z)) (by fun_prop) fun z _ => ⟨hs, trivial⟩
  classical
  let H : ℂ → ℂ ≃ₜ ℂ := fun s => if hs : s ∈ ball (0 : ℂ) 1 then
    { toFun := M s
      invFun := n s
      left_inv := fun z => hM.inj s hs trivial trivial (hn s hs _)
      right_inv := hn s hs
      continuous_toFun := hslice hc s hs
      continuous_invFun := hslice hci s hs } else Homeomorph.refl ℂ
  have h1 : ∀ s ∈ ball (0 : ℂ) 1, ∀ z, H s z = M s z := fun s hs z => by simp only [H, dite_eq_left hs]; rfl
  have h2 : ∀ s ∈ ball (0 : ℂ) 1, ∀ z, (H s).symm z = n s z := fun s hs z => by simp only [H, dite_eq_left hs]; rfl
  refine ⟨⟨H, fun z => ?_, fun z => (hM.hol z trivial).congr fun s hs => h1 s hs z, hc.congr fun p hp => h1 _ hp.1 _, hci.congr fun p hp => h2 _ hp.1 _⟩,
    fun s hs a ha => (h1 s hs a).trans (hMe s hs a ha)⟩
  rw [h1 0 (mem_ball_self one_pos)]; exact hM.start z trivial

end GeneralMultibrot.Slod
