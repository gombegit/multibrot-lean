/-
Private general-degree Multibrot. A genuine nontrivial target
flower representative with its two correct translated target
side intervals lifts to the exact ORIGINAL source fine side
class.  The terminal coordinate is derived using the actual
two-end commuting square and the actual inverse ordinary end;
there is no independent far-deck choice or upper-line surrogate.
This is the essential-gap AL6.3 marked replacement interface.
-/
module
public import GeneralMultibrot.CanonicalActualFineArcTransport
public import GeneralMultibrot.CanonicalActualMarkedInverseReplacement

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal
set_option maxHeartbeats 2200000

/-- Direct inverse marked representative of a nontrivial fine Arc
through the genuine two-end covering square. The correct target
translated ordinary limits x,y (in the two actual marked target
intervals) come from the common target class. Their inverse real
limits are the actual source marks x',y'. The whole directed
source transition is kept, including the precise far mark. -/
theorem actual_nontrivial_essential_inverse_gap
    {ι κ : Type*} {Y Y' : Set ℂ} {N : ι→Filter ℂ} {N' : κ→Filter ℂ}
    {P : ι→ℂ→ℂ} {Q : κ→ℂ→ℂ} {h : ι→ℝ} {k : κ→ℝ}
    (HS : Sys Y N P h) (HT : Sys Y' N' Q k)
    (a : Arc P h) (b : Arc Q k)
    {T V U R : ℂ→ℂ}
    (Rd : DifferentiableOn ℂ R (S (k b.e))) (Rm : MapsTo R (S (k b.e)) (S (h a.e)))
    (Tm : MapsTo T (S (h a.e)) (S (k b.e))) (TR : ∀ z∈S (k b.e),T (R z)=z)
    (Um : MapsTo U (S (h a.f)) (S (k b.f))) (Vm : MapsTo V (S (k b.f)) (S (h a.f)))
    (VU : ∀ z∈S (h a.f),V (U z)=z)
    (hSquare : ∀ z∈S (h a.e),b.T (T z)=U (a.T z))
    {J K : Set ℝ} (α : ProperIdealPath (k b.e) 0 (k b.e) J K)
    (n : ℤ) {x y x' y' : ℝ}
    (hx : α.path 0+n=(x:ℂ))
    (hy : Tendsto (fun t:ℝ=>b.T ((actualProperPath α).extend t+n)) (𝓝[<] 1) (𝓝[S (k b.f)] (y:ℂ)))
    (hR : Tendsto R (𝓝[S (k b.e)] (x:ℂ)) (𝓝 (x':ℂ)))
    (hV : Tendsto V (𝓝[S (k b.f)] (y:ℂ)) (𝓝 (y':ℂ))) :
    ∃ β : ProperIdealPath (h a.e) 0 (h a.e) univ univ,
      β.path 0=(x':ℂ)∧
      (∀ t∈Ioo (0:I) 1,β.path t=R (α.path t+n))∧
      (β.path 1).re∈a.J∧
      Tendsto (a.T∘(actualProperPath β).extend) (𝓝[<] 1) (𝓝[S (h a.f)] (y':ℂ)) := by
  let g : ℝ→ℂ := fun t=>(actualProperPath α).extend t+n
  have gc : Continuous g := (actualProperPath α).continuous_extend.add continuous_const
  have gm : MapsTo g (Ioo 0 1) (S (k b.e)) := by
    intro t ht
    change (actualProperPath α).extend t+n∈S (k b.e)
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact CanonicalIdeal.add_mem (α.interior _ ht) n
  have gL : Tendsto g (𝓝[>] (0:ℝ)) (𝓝[S (k b.e)] (x:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have gg : g 0=(x:ℂ) := by simpa [g,actualProperPath,Path.extend_zero] using hx
      rw [←gg]
      exact gc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
      exact gm ht
  let ζ := R∘g
  have ζc : ContinuousOn ζ (Ioo 0 1) := Rd.continuousOn.comp gc.continuousOn gm
  have ζm : MapsTo ζ (Ioo 0 1) (S (h a.e)) := Rm.comp gm
  have hLow : Tendsto ζ (𝓝[>] (0:ℝ)) (𝓝 (x':ℂ)) := hR.comp gL
  have hEnd : Tendsto (a.T∘ζ) (𝓝[<] (1:ℝ)) (𝓝[S (h a.f)] (y':ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(hV.comp hy).congr' ?_,?_⟩
    · filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
      change V (b.T (g t))=a.T (R (g t))
      calc
        _ = V (b.T (T (R (g t)))) := congrArg (V∘b.T) (TR _ (gm ht)).symm
        _ = V (U (a.T (R (g t)))) := congrArg V (hSquare _ (Rm (gm ht)))
        _ = _ := VU _ (a.L.m (Rm (gm ht)))
    · filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
      exact a.L.m (ζm ht)
  obtain ⟨r,hrc,hra,hrJ,hrlim,hrforward⟩ := actual_far_boundary_both HS a
  have hFar : Tendsto ζ (𝓝[<] (1:ℝ)) (𝓝 ((r y':ℂ)+(h a.e:ℂ)*Complex.I)) := by
    refine (((hrlim y').mono_right nhdsWithin_le_nhds).comp hEnd).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
    change a.T' (a.T (ζ t))=ζ t
    exact a.L.l _ (ζm ht)
  obtain ⟨β,h0,h1,hβ⟩ := actual_complete_strip_path (e:=0) (f:=h a.e) ζc ζm
    hLow hFar (by simp) (by simp)
  refine ⟨β,h0,fun t ht=>?_,?_,?_⟩
  · rw [hβ t ht]
    change R ((actualProperPath α).extend (t:ℝ)+n)=R (α.path t+n)
    rw [Path.extend_apply _ t.2]
    rfl
  · rw [h1]
    simpa using hrJ (mem_univ y')
  · refine hEnd.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
    have he := hβ ⟨t,⟨ht.1.le,ht.2.le⟩⟩ ht
    change a.T (ζ t)=a.T ((actualProperPath β).extend t)
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact congrArg a.T he.symm

end GeneralMultibrot.CanonicalFullContinuum
