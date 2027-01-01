/-
Private general-degree Multibrot. Every true completed fine contact
gap with noncusp physical endpoints has two actual ordinary real
marks which are NOT in the complete physical cusp ray mark set.
Use the actual finite side partition to label both ends, then the
actual universal-cover transition to determine the exact flower
class: one lower-lower translated interval or a true nontrivial
far-side Arc with its precise terminal marked limit. No arbitrary
symbolic side class is assigned to a physical gap.
-/
module
public import GeneralMultibrot.CanonicalActualFiniteRayMarks
public import GeneralMultibrot.CanonicalActualGapPhase

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualDynamicalSectorSeparation
set_option maxHeartbeats 2100000

/-- A completed actual gap at a noncusp physical point cannot have
any of the ordinary phases of the true landed global cusp rays,
even if that cusp itself is not locally connected. -/
theorem actual_gap_start_not_real_ray_mark {d : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈multibrotSet d) {K M : Set ℂ} {φ θ P : ℂ→ℂ} {h : ℝ}
    (E : ExteriorPair K φ θ) (hK : IsCompact K) (hKF : K⊆filledJuliaSet d c)
    (hMK : M⊆K) (R : ReflectedOrdinaryEnd θ P h)
    {p q : ℂ} (γ : Path p q) (hp : p∈K) (hpM : p∉M)
    (hγ : ∀ t∈Ioo (0:I) 1,γ t∈Kᶜ) {x : ℝ}
    (hPhase : Tendsto (θ∘γ.extend) (𝓝[>] 0) (𝓝 (R.axisPhase x))) :
    x∉actualRealRayMarks hd c M R := by
  rintro ⟨u,v,hu,hv,hLand,hOrd⟩
  let r := extendLanding (rayPt (fun (q : ℂ × ℂ) => globalChi d hd q.1 q.2) c u) v
  have rc : Continuous r := continuous_extendLanding (continuousOn_ray hd
    (globalChart d hd) hc hu) hLand
  have r0 : r 0=v := by simp [r,extendLanding]
  have rE (t : ℝ) (ht : t∈Ioc 0 1) : r t∈Kᶜ := by
    intro hz
    change extendLanding _ v t∈K at hz
    rw [extendLanding,if_pos ht.1] at hz
    exact ray_not_mem_filledJulia hd (globalChart d hd) hc hu ht.1 (hKF hz)
  have rLim : Tendsto (θ∘r) (𝓝[>] 0) (𝓝 (R.axisPhase x)) := by
    refine hOrd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [r,extendLanding,show 0<t from ht]
  exact (actual_gap_start_phase_not_cusp E hK γ hp hγ rc (r0.symm ▸ hMK hv) rE
    (fun he=>hpM (by rw [he,r0];exact hv))
    (R.axisPhase_norm x) (R.axisPhase_norm x) hPhase rLim) rfl

/-- The two actual ordinary end labels of a completed physical
fine gap with noncusp ends belong to genuine translated side
intervals of the exact finite physical mark partition. -/
theorem actual_completed_gap_side_labels {d : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈multibrotSet d) {ι : Type*} {K M : ι→Set ℂ} {Y : Set ℂ}
    {φ θ P : ι→ℂ→ℂ} {h : ι→ℝ}
    (E : ∀ i,ExteriorPair (K i) (φ i) (θ i)) (hK : ∀ i,IsCompact (K i))
    (hKF : ∀ i,K i⊆filledJuliaSet d c) (hMK : ∀ i,M i⊆K i)
    (hYK : ∀ i,Y⊆(K i)ᶜ)
    (R : ∀ i,ReflectedOrdinaryEnd (θ i) (P i) (h i))
    (m : ι→ℕ) (r : ι→ℕ→ℝ)
    (hSide : ∀ i x,x∉actualRealRayMarks hd c (M i) (R i)→
      ∃ j:Fin (m i),∃ n:ℤ,x∈Ioo (r i j+n) (r i (j+1)+n))
    {i j : ι} {p q : ℂ} (γ : Path p q)
    (hp : p∈K i) (hpM : p∉M i) (hq : q∈K j) (hqM : q∉M j)
    (hγ : ∀ t∈Ioo (0:I) 1,γ t∈Y) :
    ∃ x y : ℝ,∃ u : Fin (m i),∃ v : Fin (m j),∃ n k : ℤ,
      x∈Ioo (r i u+n) (r i (u+1)+n)∧y∈Ioo (r j v+k) (r j (v+1)+k)∧
      Tendsto (θ i∘γ.extend) (𝓝[>] (0:ℝ)) (𝓝 ((R i).axisPhase x))∧
      Tendsto (θ j∘γ.extend) (𝓝[<] (1:ℝ)) (𝓝 ((R j).axisPhase y)) := by
  obtain ⟨x,y,hx,hy⟩ := actual_completed_gap_real_marks E hK hYK R γ hp hq hγ
  have hxN := actual_gap_start_not_real_ray_mark hd hc (E i) (hK i) (hKF i) (hMK i) (R i)
    γ hp hpM (fun t ht=>hYK i (hγ t ht)) hx
  have hyRev : Tendsto (θ j∘γ.symm.extend) (𝓝[>] (0:ℝ)) (𝓝 ((R j).axisPhase y)) := by
    let a : ℝ→ℝ := fun t=>1-t
    have a0 : Tendsto a (𝓝[>] (0:ℝ)) (𝓝[<] (1:ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · have ac : Continuous a := continuous_const.sub continuous_id
        simpa [a] using (ac.tendsto (0:ℝ)).mono_left
          (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact sub_lt_self _ ht
    refine (hy.comp a0).congr ?_
    intro t
    change θ j (γ.extend (1-t))=θ j (γ.symm.extend t)
    rw [Path.extend_symm_apply]
  have hyN := actual_gap_start_not_real_ray_mark hd hc (E j) (hK j) (hKF j) (hMK j) (R j)
    γ.symm hq hqM (fun t ht=>hYK j (hγ (unitInterval.symm t) (by
      change 0<1-(t:ℝ)∧1-(t:ℝ)<1
      exact ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩))) hyRev
  obtain ⟨u,n,hu⟩ := hSide i x hxN
  obtain ⟨v,k,hv⟩ := hSide j y hyN
  exact ⟨x,y,u,v,n,k,hu,hv,hx,hy⟩

/-- Genuine flower and marked-side class of EVERY actual physical
completed fine gap whose ends avoid the specified cusp vertices.
The exact terminal translate or exact nontrivial far transition is
part of the result, together with the two actual side labels. -/
theorem actual_completed_gap_full_side_class {d : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈multibrotSet d) {ι : Type*} {K M : ι→Set ℂ} {Y : Set ℂ}
    {φ θ P : ι→ℂ→ℂ} {h : ι→ℝ} {N : ι→Filter ℂ}
    (H : Sys Y N P h) (hY : IsOpen Y)
    (E : ∀ i,ExteriorPair (K i) (φ i) (θ i)) (hK : ∀ i,IsCompact (K i))
    (hKF : ∀ i,K i⊆filledJuliaSet d c) (hMK : ∀ i,M i⊆K i)
    (hYK : ∀ i,Y⊆(K i)ᶜ)
    (R : ∀ i,ReflectedOrdinaryEnd (θ i) (P i) (h i))
    (m : ι→ℕ) (r : ι→ℕ→ℝ)
    (hSide : ∀ i x,x∉actualRealRayMarks hd c (M i) (R i)→
      ∃ j:Fin (m i),∃ n:ℤ,x∈Ioo (r i j+n) (r i (j+1)+n))
    {i j : ι} {p q : ℂ} (γ : Path p q)
    (hp : p∈K i) (hpM : p∉M i) (hq : q∈K j) (hqM : q∉M j)
    (hγ : ∀ t∈Ioo (0:I) 1,γ t∈Y) :
    ∃ x y : ℝ,∃ u : Fin (m i),∃ v : Fin (m j),∃ n k : ℤ,
      x∈Ioo (r i u+n) (r i (u+1)+n)∧y∈Ioo (r j v+k) (r j (v+1)+k)∧
      ∃ T T',∃ L : Lift (P i) (P j) (h i) (h j) T T',
        ∃ e : ℝ,∃ β : ProperIdealPath (h i) 0 e univ univ,
          β.path 0=(x:ℂ)∧(∀ t∈Ioo (0:I) 1,P i (β.path t)=γ t)∧
          ((i=j∧e=0∧∃ a : ℤ,β.path 1=((y-(a:ℝ)):ℂ)∧
              (∀ z∈S (h i),T z=z+a))∨
            (e=h i∧Nt (h i) (h j) T∧(β.path 1).re∈Jv (h i) (h j) T∧
              Tendsto T (𝓝[S (h i)] (β.path 1)) (𝓝[S (h j)] (y:ℂ)))) := by
  obtain ⟨x,y,u,v,n,k,hu,hv,hx,hy⟩ := actual_completed_gap_side_labels hd hc E hK hKF hMK hYK R m r hSide γ hp hpM hq hqM hγ
  have hm : MapsTo γ.extend (Ioo (0:ℝ) 1) Y := by
    intro t ht
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact hγ _ ht
  obtain ⟨T,T',L,e,β,hβ0,hβ,hClass⟩ := actual_fine_gap_marked_class H hY E hYK R x y
    γ.continuous_extend.continuousOn hm hx hy
  refine ⟨x,y,u,v,n,k,hu,hv,T,T',L,e,β,hβ0,?_,hClass⟩
  intro t ht
  simpa [Path.extend_apply _ t.2] using hβ t ht

end GeneralMultibrot.CanonicalFullContinuum
