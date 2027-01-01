/-
Private general-degree Multibrot. A real proper arc between a marked
inner end and the actual upper end lifts through the genuine degree-e
cover to e distinct proper arcs on the selected inverse island.
Every interior parameter and its physical image is retained exactly;
distinct low sheets stay distinct along the whole curve.
-/
module
public import GeneralMultibrot.CanonicalActualPeripheralUpperEnd
public import GeneralMultibrot.CanonicalProperIdealSlides
public import GeneralMultibrot.TauCeti.Topology.Path.Extend.Ioo

@[expose] public section
open Set Filter Topology Metric Function Complex unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal
set_option maxHeartbeats 1800000

/-- Lift an actual entire proper ideal arc on a slightly shifted deck,
with genuine two-end limits of the inverse universal map. -/
theorem actual_proper_ideal_inverse_lift {h k : ℝ} {J K : Set ℝ} {R : ℂ→ℂ}
    (Rd : DifferentiableOn ℂ R (S k)) (Rm : MapsTo R (S k) (S h))
    (Rlo : ∀ x : ℝ,∃ y : ℝ,Tendsto R (𝓝[S k] (x:ℂ)) (𝓝 (y:ℂ)))
    (Rup : ∀ x : ℝ,∃ y : ℝ,Tendsto R (𝓝[S k] ((x:ℂ)+k*Complex.I))
      (𝓝 ((y:ℂ)+h*Complex.I)))
    (α : ProperIdealPath k 0 k J K) (j : ℤ) :
    ∃ β : ProperIdealPath h 0 h univ univ,
      ∀ t∈Ioo (0:I) 1,β.path t=R (α.path t+j) := by
  let γ : Path (α.path 0) (α.path 1) := ⟨α.path,rfl,rfl⟩
  let g : ℝ→ℂ := fun t=>R (γ.extend t+j)
  have hm : ∀ t∈Ioo (0:ℝ) 1,γ.extend t+j∈S k := by
    intro t ht
    rw [γ.extend_apply ⟨ht.1.le,ht.2.le⟩]
    exact CanonicalIdeal.add_mem (α.interior _ ht) j
  have hExtC : Continuous (fun t:ℝ=>γ.extend t+(j:ℂ)) := γ.continuous_extend.add continuous_const
  have gc : ContinuousOn g (Ioo (0:ℝ) 1) :=
    Rd.continuousOn.comp hExtC.continuousOn hm
  let x := (α.path 0).re+(j:ℝ)
  let y := (α.path 1).re+(j:ℝ)
  have hx : α.path 0+j=(x:ℂ) := by
    apply Complex.ext
    · simp [x]
    · simp [α.start.2]
  have hy : α.path 1+j=(y:ℂ)+k*Complex.I := by
    apply Complex.ext
    · simp [y]
    · simp [α.finish.2]
  obtain ⟨x',hx'⟩ := Rlo x
  obtain ⟨y',hy'⟩ := Rup y
  have hl : Tendsto (fun t:ℝ=>γ.extend t+j) (𝓝[>] (0:ℝ)) (𝓝[S k] (x:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have h := hExtC.continuousAt (x:=(0:ℝ)) |>.tendsto
      simpa [γ,hx] using h.mono_left (show 𝓝[>] (0:ℝ)≤𝓝 (0:ℝ) from nhdsWithin_le_nhds)
    · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t ht
      exact hm _ ht
  have hr : Tendsto (fun t:ℝ=>γ.extend t+j) (𝓝[<] (1:ℝ))
      (𝓝[S k] ((y:ℂ)+k*Complex.I)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have h := hExtC.continuousAt (x:=(1:ℝ)) |>.tendsto
      simpa [γ,hy] using h.mono_left (show 𝓝[<] (1:ℝ)≤𝓝 (1:ℝ) from nhdsWithin_le_nhds)
    · filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t ht
      exact hm _ ht
  let η := Path.ofContinuousOnIoo (show (0:ℝ)<1 by norm_num) gc (hx'.comp hl) (hy'.comp hr)
  have hη : ∀ t∈Ioo (0:I) 1,η t=R (α.path t+j) := by
    intro t ht
    rw [show η t=g (AffineMap.lineMap (0:ℝ) 1 (t:ℝ)) from Path.ofContinuousOnIoo_apply_of_mem_Ioo _ _ _ _ ht]
    simp [g,γ,AffineMap.lineMap_apply_ring,Path.extend_apply]
  let β : ProperIdealPath h 0 h univ univ :=
    ⟨η.toContinuousMap,fun t ht=>by change η t∈S h;rw [hη t ht];exact Rm (CanonicalIdeal.add_mem (α.interior _ ht) j),
      by simp [η.source],by simp [η.target]⟩
  exact ⟨β,hη⟩

/-- For every one of the actual peripheral sheets, choose a genuine
inverse proper arc. Distinct source low sheets remain physically
distinct on the entire open path by true F-cover uniqueness. -/
theorem actual_cover_proper_periodic_lifts {Y Y' : Set ℂ} {N N' : Filter ℂ}
    {P Q T R F : ℂ→ℂ} {h k : ℝ} {e : ℤ} (he : 0<e)
    (A : AF Y N P h) (B : AF Y' N' Q k)
    (Fm : MapsTo F Y Y') (Fc : IsCoveringMap Fm.restrict)
    (Rd : DifferentiableOn ℂ R (S k)) (Tm : MapsTo T (S h) (S k)) (Rm : MapsTo R (S k) (S h))
    (hRT : ∀ z∈S h,R (T z)=z) (hTR : ∀ z∈S k,T (R z)=z)
    (Te : ∀ z∈S h,Q (T z)=F (P z)) (Tp : ∀ z∈S h,T (z+1)=T z+e)
    (Rlow : ∀ ε>0,∃ δ>0,∀ z∈S k,z.im<δ→(R z).im<ε)
    (Rlo : ∀ x : ℝ,∃ y : ℝ,Tendsto R (𝓝[S k] (x:ℂ)) (𝓝 (y:ℂ)))
    (Rup : ∀ x : ℝ,∃ y : ℝ,Tendsto R (𝓝[S k] ((x:ℂ)+k*Complex.I))
      (𝓝 ((y:ℂ)+h*Complex.I)))
    {J K : Set ℝ} (α : ProperIdealPath k 0 k J K) :
    ∃ β : Fin e.toNat→ProperIdealPath h 0 h univ univ,
      (∀ i t,t∈Ioo (0:I) 1→ (β i).path t=R (α.path t+(i.val:ℂ)))∧
      (∀ i t,t∈Ioo (0:I) 1→F (P ((β i).path t))=Q (α.path t))∧
      ∀ t∈Ioo (0:I) 1,Injective (fun i=>P ((β i).path t)) := by
  classical
  have hLift : ∀ i : Fin e.toNat,∃ β : ProperIdealPath h 0 h univ univ,
      ∀ t∈Ioo (0:I) 1,β.path t=R (α.path t+(i.val:ℂ)) := by
    intro i
    obtain ⟨β,hβ⟩ := actual_proper_ideal_inverse_lift Rd Rm Rlo Rup α (i.val:ℤ)
    exact ⟨β,fun t ht=>by simpa using hβ t ht⟩
  choose β hβ using hLift
  have hTm (i : Fin e.toNat) (t : I) (ht : t∈Ioo (0:I) 1) :
      T ((β i).path t)=α.path t+(i.val:ℂ) := by
    rw [hβ i t ht,hTR _ (by simpa using CanonicalIdeal.add_mem (α.interior t ht) (i.val:ℤ))]
  have hF (i : Fin e.toNat) (t : I) (ht : t∈Ioo (0:I) 1) :
      F (P ((β i).path t))=Q (α.path t) := by
    rw [←Te _ ((β i).interior t ht),hTm i t ht]
    simpa using B.per (α.interior t ht) (i.val:ℤ)
  obtain ⟨ε,hε,hP⟩ := A.inj
  obtain ⟨δ,hδ,hR⟩ := Rlow ε hε
  have hEv : ∀ᶠ t : I in 𝓝 (0:I),(α.path t).im<δ := by
    have h := (continuous_im.comp α.path.continuous).continuousAt (x:=(0:I)) |>.tendsto
    exact h.eventually (gt_mem_nhds (by change (α.path 0).im<δ;rw [α.start.2];exact hδ))
  obtain ⟨η,hη,hηB⟩ := Metric.mem_nhds_iff.mp hEv
  let u := min η 1/2
  have hu : 0<u := half_pos (lt_min hη one_pos)
  have huη : u<η := (half_lt_self (lt_min hη one_pos)).trans_le (min_le_left _ _)
  have hu1 : u<1 := (half_lt_self (lt_min hη one_pos)).trans_le (min_le_right _ _)
  let t₀ : I := ⟨u,hu.le,hu1.le⟩
  have ht₀ : t₀∈Ioo (0:I) 1 := ⟨hu,hu1⟩
  have ht₀B : t₀∈ball (0:I) η := by
    change dist u (0:ℝ)<η
    simpa [Real.dist_eq,abs_of_pos hu] using huη
  have ht₀δ := hηB ht₀B
  have hβlow : ∀ i,((β i).path t₀).im<ε := by
    intro i
    rw [hβ i t₀ ht₀]
    exact hR _ (by simpa using CanonicalIdeal.add_mem (α.interior t₀ ht₀) (i.val:ℤ)) (by simpa using ht₀δ)
  have hInt := actual_peripheral_lift_int_shift Tp
  have hLoI : Injective (fun i=>P ((β i).path t₀)) := by
    intro i j heq
    obtain ⟨n,hn⟩ := hP _ ((β i).interior t₀ ht₀) _ ((β j).interior t₀ ht₀) (hβlow i) (hβlow j) heq
    have h := congrArg T hn
    rw [hTm j t₀ ht₀,hInt _ ((β i).interior t₀ ht₀) n,hTm i t₀ ht₀] at h
    have hR := congrArg Complex.re h
    simp [Complex.mul_re] at hR
    have hE : (j.val:ℤ)=(i.val:ℤ)+n*e := by
      exact_mod_cast (show (j.val:ℝ)=(i.val:ℝ)+(n:ℝ)*(e:ℝ) from by linarith)
    have hi0 : (0:ℤ) ≤ (i.val:ℤ) := by omega
    have hj0 : (0:ℤ) ≤ (j.val:ℤ) := by omega
    have hi : (i.val:ℤ)<e := by omega
    have hj : (j.val:ℤ)<e := by omega
    have hM := congrArg (fun n : ℤ=>n%e) hE
    rw [Int.add_mul_emod_self_right,Int.emod_eq_of_lt hi0 hi,Int.emod_eq_of_lt hj0 hj] at hM
    exact Fin.ext (by omega)
  refine ⟨β,hβ,hF,?_⟩
  intro t ht i j heq
  let D := Ioo (0:I) 1
  have : PreconnectedSpace D := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  let g (i : Fin e.toNat) : D→Y := fun t=>⟨P ((β i).path t),A.maps ((β i).interior t t.2)⟩
  have hG (i : Fin e.toNat) : Continuous (g i) :=
    (continuousOn_iff_continuous_domRestrict.mp
      (A.diff.continuousOn.comp (β i).path.continuous.continuousOn (β i).interior)).subtype_mk _
  have hEq : Fm.restrict∘g i=Fm.restrict∘g j := by
    funext z
    apply Subtype.ext
    exact (hF i z z.2).trans (hF j z z.2).symm
  have hBase : g i ⟨t,ht⟩=g j ⟨t,ht⟩ := Subtype.ext heq
  have h := Fc.eq_of_comp_eq (hG i) (hG j) hEq ⟨t,ht⟩ hBase
  exact hLoI (congrArg Subtype.val (congrFun h ⟨t₀,ht₀⟩))

end GeneralMultibrot.CanonicalFullContinuum
