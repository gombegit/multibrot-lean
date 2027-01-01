/-
Private general-degree Multibrot AL6.3. A literal actual
side-trivial or adjacent-hop class traverses at most ONE mark,
using the actual mark-free open side intervals, irrespective of
the number of petals. Its completed physical lower-lower gap
has the two genuine ordinary phases of the chosen ideal lift.
-/
module
public import GeneralMultibrot.CanonicalActualIntrinsicPathImage
public import GeneralMultibrot.CanonicalActualFanHopReplacement
public import GeneralMultibrot.CanonicalActualGapMarkedClass

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalActualIntrinsicPathImage
open GeneralMultibrot.CanonicalQuadCore (S)
noncomputable section
namespace GeneralMultibrot.CanonicalActualHopMarkCount
set_option maxHeartbeats 1300000

/-- Same or adjacent true open intervals, each containing no cusp
mark, allow at most one marked point between their interior labels. -/
theorem actual_hop_at_most_one_mark {M:Set ℝ}{a b c d x y:ℝ}
    (hx:x∈Ioo a b)(hy:y∈Ioo c d)
    (hA:Disjoint M (Ioo a b))(hB:Disjoint M (Ioo c d))
    (hHop:(a=c∧b=d)∨b=c∨d=a):
    ∀u∈Ioo (min x y) (max x y),u∈M→∀v∈Ioo (min x y) (max x y),v∈M→u=v:=by
  intro u hu huM v hv hvM
  rcases hHop with ⟨rfl,rfl⟩|he|he
  · have hMu:u∈Ioo a b:=⟨(lt_min hx.1 hy.1).trans hu.1,hu.2.trans (max_lt hx.2 hy.2)⟩
    exact (disjoint_left.1 hA huM hMu).elim
  · have hxy:x<y:=hx.2.trans (by rw [he];exact hy.1)
    rw [min_eq_left hxy.le,max_eq_right hxy.le] at hu hv
    have hEq(z:ℝ)(hz:z∈Ioo x y)(hzM:z∈M):z=b:=by
      rcases lt_trichotomy z b with h|he'|h
      · exact (disjoint_left.1 hA hzM ⟨hx.1.trans hz.1,h⟩).elim
      · exact he'
      · exact (disjoint_left.1 hB hzM ⟨he ▸ h,hz.2.trans hy.2⟩).elim
    exact (hEq u hu huM).trans (hEq v hv hvM).symm
  · have hyx:y<x:=hy.2.trans (by rw [he];exact hx.1)
    rw [min_eq_right hyx.le,max_eq_left hyx.le] at hu hv
    have hEq(z:ℝ)(hz:z∈Ioo y x)(hzM:z∈M):z=d:=by
      rcases lt_trichotomy z d with h|he'|h
      · exact (disjoint_left.1 hB hzM ⟨hy.1.trans hz.1,h⟩).elim
      · exact he'
      · exact (disjoint_left.1 hA hzM ⟨he ▸ h,hz.2.trans hx.2⟩).elim
    exact (hEq u hu huM).trans (hEq v hv hvM).symm

/-- The actual marked lower-lower gap from a genuine same/adjacent
side representative has a certified one-mark bound in its chosen
actual universal end. No symbolic cusp count appears. -/
theorem actual_trivial_hop_rep_at_most_one_mark {ι:Type*}{P:ι→ℂ→ℂ}{h:ι→ℝ}{b:ℕ}
    (l u:ι→Fin b→ℝ)(M:ι→Set ℝ)(hFree:∀e j (n:ℤ),Disjoint (M e) (Ioo (l e j+n) (u e j+n)))
    (γ:C(I,ℂ))(hγ:actualTrivialOrHopRep (P:=P) (h:=h) l u γ):
    ∃e:ι,∃β:ProperIdealPath (h e) 0 0 univ univ,
      (∀t∈Ioo (0:I) 1,P e (β.path t)=γ t)∧
      ∀x∈Ioo (min (β.path 0).re (β.path 1).re) (max (β.path 0).re (β.path 1).re),x∈M e→
        ∀y∈Ioo (min (β.path 0).re (β.path 1).re) (max (β.path 0).re (β.path 1).re),y∈M e→x=y:=by
  obtain ⟨e,j,k,n,m,β,hx,hy,hβ,hHop⟩:=hγ
  exact ⟨e,β,hβ,actual_hop_at_most_one_mark hx hy (hFree e j n) (hFree e k m) hHop⟩

/-- Genuine terminal lower ideal mark limit (not a full physical
boundary-continuity assumption). -/
theorem actual_proper_lower_finish_limit {h:ℝ}{J K:Set ℝ}
    (β:ProperIdealPath h 0 0 J K):
    Tendsto (actualProperPath β).extend (𝓝[<] (1:ℝ)) (𝓝[S h] ((β.path 1).re:ℂ)):=by
  have h1:β.path 1=((β.path 1).re:ℂ):=by apply Complex.ext <;> simp [β.finish.2]
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have he:=((actualProperPath β).continuous_extend.continuousAt (x:=(1:ℝ))).tendsto.mono_left
      (show 𝓝[<] (1:ℝ)≤𝓝 1 from nhdsWithin_le_nhds)
    have hh:(actualProperPath β).extend 1=((β.path 1).re:ℂ):=(Path.extend_one _).trans h1
    rwa [hh] at he
  · filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact β.interior _ ht

/-- The physical completed lower-lower path has honest ordinary
unit-circle directions at both endpoints, derived from its actual
specified proper lift and the genuine reflected ordinary end. -/
theorem actual_lower_gap_physical_phases {θ P:ℂ→ℂ}{h:ℝ}(R:ReflectedOrdinaryEnd θ P h)
    {J K:Set ℝ}(β:ProperIdealPath h 0 0 J K){p q:ℂ}(γ:Path p q)
    (hγ:∀t∈Ioo (0:I) 1,P (β.path t)=γ t):
    Tendsto (θ∘γ.extend) (𝓝[>] (0:ℝ)) (𝓝 (R.axisPhase (β.path 0).re))∧
      Tendsto (θ∘γ.extend) (𝓝[<] (1:ℝ)) (𝓝 (R.axisPhase (β.path 1).re)):=by
  constructor
  · refine ((actual_reflected_general_phase R _).comp (actual_proper_lower_start_limit β)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    change θ (P ((actualProperPath β).extend t))=θ (γ.extend t)
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩,Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    change θ (P (β.path ⟨t,ht.1.le,ht.2.le⟩))=θ (γ ⟨t,ht.1.le,ht.2.le⟩)
    exact congrArg θ (hγ ⟨t,ht.1.le,ht.2.le⟩ ⟨ht.1,ht.2⟩)
  · refine ((actual_reflected_general_phase R _).comp (actual_proper_lower_finish_limit β)).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
    change θ (P ((actualProperPath β).extend t))=θ (γ.extend t)
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩,Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    change θ (P (β.path ⟨t,ht.1.le,ht.2.le⟩))=θ (γ ⟨t,ht.1.le,ht.2.le⟩)
    exact congrArg θ (hγ ⟨t,ht.1.le,ht.2.le⟩ ⟨ht.1,ht.2⟩)

end GeneralMultibrot.CanonicalActualHopMarkCount
