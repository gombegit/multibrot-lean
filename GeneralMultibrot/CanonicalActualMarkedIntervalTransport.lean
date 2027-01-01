/-
Private general-degree Multibrot. The genuine global co-landing
ray marks of a prescribed set of source/target cusp vertices are
exactly transported by the true peripheral analytic covering:
the real source mark set is the full inverse image of the real
target mark set.  Thus strict monotone continuation sends EACH
complete consecutive marked interval to a consecutive interval,
including both physical degree-one and critical degree-d cases.
-/
module
public import GeneralMultibrot.CanonicalActualConsecutiveMarkTransport

@[expose] public section
open Set Filter Topology Metric Complex Function
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.DynamicalRays GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualDynamicalBoettcher
set_option maxHeartbeats 2500000

/-- Actual real mark set formed only from genuinely landed global
rays at the designated physical vertices. It is not a symbolic
mark list or an inaccessible prime-end label. -/
def actualRealRayMarks {d : ℕ} (hd : 2≤d) (c : ℂ) (M : Set ℂ)
    {θ P : ℂ→ℂ} {h : ℝ} (R : ReflectedOrdinaryEnd θ P h) : Set ℝ :=
  {x|∃ u p : ℂ,‖u‖=1∧p∈M∧
    Tendsto (rayPt (fun (p : ℂ × ℂ) => globalChi d hd p.1 p.2) c u) (𝓝[>] 0) (𝓝 p)∧
    Tendsto (θ∘rayPt (fun (p : ℂ × ℂ) => globalChi d hd p.1 p.2) c u)
      (𝓝[>] 0) (𝓝 (R.axisPhase x))}

/-- A true ray landing in K is eventually in every actual physical
punctured neighborhood of K contained in the prescribed source. -/
lemma actual_global_ray_eventually_in_collar {d : ℕ} (hd : 2≤d) {c u p : ℂ}
    (hc : c∈multibrotSet d) (hu : ‖u‖=1)
    {K Y : Set ℂ} (hKF : K⊆filledJuliaSet d c) (hp : p∈K)
    (hN : ∃ O∈𝓝ˢ K,O\K⊆Y)
    (hL : Tendsto (rayPt (fun (p : ℂ × ℂ) => globalChi d hd p.1 p.2) c u) (𝓝[>] 0) (𝓝 p)) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,rayPt (fun (p : ℂ × ℂ) => globalChi d hd p.1 p.2) c u t∈Y := by
  obtain ⟨O,hO,hOY⟩ := hN
  filter_upwards [self_mem_nhdsWithin,hL.eventually (mem_nhdsSet_iff_forall.mp hO p hp)] with t ht hOt
  exact hOY ⟨hOt,fun hk=>ray_not_mem_filledJulia hd (globalChart d hd) hc hu ht (hKF hk)⟩

/-- Complete real mark equivalence, with the exact physical inverse
vertex set. Every source mark maps to a target mark, and EVERY real
preimage of a target mark is a true source ray mark. -/
theorem actual_real_ray_marks_cover_iff {d : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈multibrotSet d)
    {K K' Y Y' M M' : Set ℂ} {φ θ φ' θ' P Q T V : ℂ→ℂ}
    {h k : ℝ}
    (E : ExteriorPair K φ θ) (E' : ExteriorPair K' φ' θ')
    (hK : IsCompact K) (hK' : IsCompact K')
    (hKF : K⊆filledJuliaSet d c) (hK'F : K'⊆filledJuliaSet d c)
    (hY : Y⊆Kᶜ) (hY' : Y'⊆K'ᶜ)
    (hNear : ∃ O∈𝓝ˢ K,O\K⊆Y) (hNear' : ∃ O∈𝓝ˢ K',O\K'⊆Y')
    (hM : M=K∩(criticalIter d c)⁻¹' M') (hM' : M'⊆K')
    (A : AF Y (𝓝ˢ K) P h) (B : AF Y' (𝓝ˢ K') Q k)
    (R : ReflectedOrdinaryEnd θ P h) (R' : ReflectedOrdinaryEnd θ' Q k)
    (Tm : MapsTo T (S h) (S k)) (Vm : MapsTo V (S k) (S h))
    (Te : ∀ z∈S h,Q (T z)=criticalIter d c (P z))
    (Ve : ∀ w∈S k,criticalIter d c (P (V w))=Q w)
    {b : ℝ→ℝ}
    (Tlim : ∀ x :ℝ,Tendsto T (𝓝[S h] (x:ℂ)) (𝓝 (b x:ℂ)))
    (Vlim : ∀ x :ℝ,Tendsto V (𝓝[S k] (b x:ℂ)) (𝓝 (x:ℂ))) :
    ∀ x : ℝ,x∈actualRealRayMarks hd c M R↔b x∈actualRealRayMarks hd c M' R' := by
  have hdR : 0<(d:ℝ) := by exact_mod_cast (show 0<d by omega)
  let χ₀ := fun (p : ℂ × ℂ) => globalChi d hd p.1 p.2
  have hScale : Tendsto (fun t :ℝ=>t/d) (𝓝[>] 0) (𝓝[>] 0) := by
    simpa [div_eq_mul_inv,mul_comm] using positive_scale_left_end (inv_pos.mpr hdR)
  intro x
  constructor
  · rintro ⟨u,p,hu,hp,hLand,hPhase⟩
    have hpK : p∈K := (hM ▸ hp).1
    have hp' : criticalIter d c p∈M' := (hM ▸ hp).2
    have hU : ‖u^d‖=1 := by simp [norm_pow,hu]
    have hf : Continuous (criticalIter d c) := by unfold criticalIter;fun_prop
    have hLand' : Tendsto (rayPt χ₀ c (u^d)) (𝓝[>] 0) (𝓝 (criticalIter d c p)) := by
      refine ((hf.continuousAt.tendsto.comp hLand).comp hScale).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      change criticalIter d c (rayPt χ₀ c u (t/d))=rayPt χ₀ c (u^d) t
      rw [map_ray hd (globalChart d hd) hc hu (div_pos ht hdR),
        show (d:ℝ)*(t/d)=t by field_simp]
    obtain ⟨q,hq,hqL⟩ := actual_global_landed_ray_ordinary_phase hd hc E' hK' hK'F hU (hM' hp') hLand'
    have hγY := actual_global_ray_eventually_in_collar hd hc hu hKF hpK hNear hLand
    have hPhase' : Tendsto (θ'∘criticalIter d c∘rayPt χ₀ c u) (𝓝[>] 0) (𝓝 q) := by
      refine (hqL.comp (positive_scale_left_end hdR)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      change θ' (rayPt χ₀ c (u^d) ((d:ℝ)*t))=θ' (criticalIter d c (rayPt χ₀ c u t))
      rw [map_ray hd (globalChart d hd) hc hu ht]
    have hqEq := actual_ray_intrinsic_mark_cover_transport (Y':=Y') E E' hY A R R' Tm Te Tlim x hγY hPhase hPhase'
    exact ⟨u^d,criticalIter d c p,hU,hp',hLand',hqEq ▸ hqL⟩
  · rintro ⟨v,p,hv,hp,hLand,hPhase⟩
    have hγY := actual_global_ray_eventually_in_collar hd hc hv hK'F (hM' hp) hNear' hLand
    obtain ⟨u,z,hu,hPow,hz,hze,hzL,hzP⟩ := actual_inverse_global_ray_intrinsic_mark
      hd hc E E' hK hKF hY' A B R R' Vm Ve (Vlim x) hv hLand hγY hPhase
    have hzM : z∈M := by
      rw [hM]
      refine ⟨hz,?_⟩
      change criticalIter d c z∈M'
      rwa [hze]
    exact ⟨u,z,hu,hzM,hzL,hzP⟩

/-- Exact consecutive interval preservation for the unwrapped
real boundary map. Neither an endpoint deck choice nor absence of
interior physical marks is assumed in the target. -/
theorem actual_consecutive_real_marks_transport {B C : Set ℝ} {b : ℝ→ℝ}
    (bm : StrictMono b) (bs : Surjective b)
    (hMarks : ∀ x:ℝ,x∈B↔b x∈C) {a z : ℝ}
    (haz : a<z) (ha : a∈B) (hz : z∈B) (hGap : Disjoint (Ioo a z) B) :
    b a<b z∧b a∈C∧b z∈C∧Disjoint (Ioo (b a) (b z)) C∧
      b '' Ioo a z=Ioo (b a) (b z) := by
  have hImg : b '' Ioo a z = Ioo (b a) (b z) := by
    ext v;constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨bm hw.1,bm hw.2⟩
    · intro hv
      obtain ⟨w,hw⟩ := bs v
      exact ⟨w,⟨bm.lt_iff_lt.mp (hw.symm ▸ hv.1),bm.lt_iff_lt.mp (hw.symm ▸ hv.2)⟩,hw⟩
  refine ⟨bm haz,(hMarks a).mp ha,(hMarks z).mp hz,?_,hImg⟩
  rw [←hImg,disjoint_left]
  rintro v ⟨w,hw,rfl⟩ hv
  exact disjoint_left.mp hGap hw ((hMarks w).mpr hv)

/-- Actual degree-e reflected boundary map sends a source adjacent
pair to a target adjacent pair, preserving the full open interval.
In particular the precise target side label is not an arbitrary
relabeling of the integer deck. -/
theorem actual_degree_mark_interval_transport {B C : Set ℝ} {b : ℝ→ℝ} {e : ℤ}
    (he : 0<e) (bc : Continuous b) (bm : StrictMono b)
    (bp : ∀ x,b (x+1)=b x+(e:ℝ))
    (hMarks : ∀ x:ℝ,x∈B↔b x∈C) {a z : ℝ}
    (haz : a<z) (ha : a∈B) (hz : z∈B) (hGap : Disjoint (Ioo a z) B) :
    b a<b z∧b a∈C∧b z∈C∧Disjoint (Ioo (b a) (b z)) C∧
      b '' Ioo a z=Ioo (b a) (b z) :=
  actual_consecutive_real_marks_transport bm (actual_periodic_real_cover_surjective he bc bp)
    hMarks haz ha hz hGap

end GeneralMultibrot.CanonicalFullContinuum
