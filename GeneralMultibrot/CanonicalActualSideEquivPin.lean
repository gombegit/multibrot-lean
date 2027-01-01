/-
Private general-degree Multibrot. A complete genuine translated
real side class is not merely a pair of circular labels: its two
independent deck shifts must satisfy the actual flower transition.
This transports an actual proper representative of any equivalent
wide target class to the precise ORIGINAL normalized endpoint
intervals and far transition, as needed for the actual AL6.3
essential inverse-gap replacement.
-/
module
public import GeneralMultibrot.CanonicalPhysicalWideClassCount
public import GeneralMultibrot.CanonicalActualPickedGapClass
public import GeneralMultibrot.CanonicalActualEssentialInverseGap

@[expose] public section
open Set Filter Topology Function Complex unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalIdeal
open CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalFullContinuum

/-- If the chosen wide geodesic is in the same genuine marked
class as the original image gap, its positive-time lift translated
by a single actual start deck turn has the exact original near
and far marker intervals. The terminal deck offset is dictated
by the SAME transition equality. -/
theorem actual_side_equiv_real_pin {ι : Type*} {P : ι→ℂ→ℂ} {h : ι→ℝ} {b : ℕ}
    (l u : ι→Fin b→ℝ) (a b' : SideDatum P h b) (heq : a.Equiv b')
    {J K : Set ℝ} (α : ProperIdealPath (h b'.arc.e) 0 (h b'.arc.e) J K)
    (hx : (α.path 0).re∈Ioo (l b'.arc.e b'.left+b'.lx) (u b'.arc.e b'.left+b'.lx))
    (y : ℝ) (hy : y∈Ioo (l b'.arc.f b'.right+b'.rx) (u b'.arc.f b'.right+b'.rx))
    (hLim : Tendsto (b'.arc.T∘(actualProperPath α).extend) (𝓝[<] (1:ℝ)) (𝓝[S (h b'.arc.f)] (y:ℂ))) :
    ∃ n m : ℤ, a.arc.e=b'.arc.e ∧ a.arc.f=b'.arc.f ∧
      (α.path 0).re+(n:ℝ)∈Ioo (l a.arc.e a.left+a.lx) (u a.arc.e a.left+a.lx) ∧
      y+(m:ℝ)∈Ioo (l a.arc.f a.right+a.rx) (u a.arc.f a.right+a.rx) ∧
      Tendsto (fun t:ℝ=>a.arc.T ((actualProperPath α).extend t+n)) (𝓝[<] 1)
        (𝓝[S (h a.arc.f)] ((y+(m:ℝ)):ℂ)) := by
  obtain ⟨ee,ef,el,er,n,m,hn,hm,hShift⟩ := heq
  have hx' : (α.path 0).re+(-n:ℤ)∈Ioo (l a.arc.e a.left+a.lx) (u a.arc.e a.left+a.lx) := by
    rw [ee,el]
    push_cast at hn ⊢
    have hnr : (a.lx:ℝ)+(n:ℝ)=(b'.lx:ℝ) := by exact_mod_cast hn
    constructor <;> linarith [hx.1,hx.2]
  have hy' : y+(-m:ℤ)∈Ioo (l a.arc.f a.right+a.rx) (u a.arc.f a.right+a.rx) := by
    rw [ef,er]
    have hmr : (a.rx:ℝ)+(m:ℝ)=(b'.rx:ℝ) := by exact_mod_cast hm
    push_cast
    constructor <;> linarith [hy.1,hy.2]
  refine ⟨-n,-m,ee,ef,hx',hy',?_⟩
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have ht := (hLim.mono_right nhdsWithin_le_nhds).sub_const (m:ℂ)
    have ht' : Tendsto (fun t:ℝ=>b'.arc.T ((actualProperPath α).extend t)-(m:ℂ))
        (𝓝[<] 1) (𝓝 ((y:ℂ)+((-m:ℤ):ℂ))) := by push_cast;simpa [Function.comp_def,sub_eq_add_neg] using ht
    refine ht'.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
    have hz : (actualProperPath α).extend t∈S (h b'.arc.e) := by
      rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
      exact α.interior _ ht
    have hzz : (actualProperPath α).extend t+(-n:ℤ)∈S (h a.arc.e) := ee.symm ▸ add_mem hz _
    have he := hShift _ hzz
    rw [show (actualProperPath α).extend t+((-n:ℤ):ℂ)+(n:ℂ)=(actualProperPath α).extend t by push_cast;ring] at he
    rw [he]
    ring
  · filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
    have hz : (actualProperPath α).extend t∈S (h b'.arc.e) := by
      rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
      exact α.interior _ ht
    exact a.arc.L.m (ee.symm ▸ add_mem hz _)

end GeneralMultibrot.CanonicalIdeal
