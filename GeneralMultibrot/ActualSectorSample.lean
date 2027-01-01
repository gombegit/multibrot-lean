/-
A true sample point of each backward raw core, obtained by perturbing an
actual landed periodic ray to the right. The sample chooses the physical
side before any capture or univalence is assumed.
-/
module
public import GeneralMultibrot.ActualRawSectorTarget
public import GeneralMultibrot.ActualMarkedPreimageIsolation
@[expose] public section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualRawSectorTarget
open GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualTubeSheetSelection
open GeneralMultibrot.ActualMarkedPreimageIsolation
open GeneralMultibrot.LittleReturnGeometry
namespace GeneralMultibrot.ActualSectorSample
set_option maxHeartbeats 1000000

/-- An actual ray landing at p supplies arbitrarily small positive
right-angle perturbations within any open neighborhood of p. -/
theorem actual_right_ray_sample {d : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈multibrotSet d) {p : ℂ} {α H E : ℝ}
    (hH : 0<H) (hE : 0<E)
    (hland : Tendsto (fun u=>physicalStrip hd c (u,α)) (𝓝[>] 0) (𝓝 p))
    {W : Set ℂ} (hWo : IsOpen W) (hpW : p∈W) :
    ∃ t∈Ioo 0 H,∃ e∈Ioo 0 E,physicalStrip hd c (t,α+e)∈W := by
  have hnear := hland.eventually (hWo.mem_nhds hpW)
  have hsmall : ∀ᶠ v : ℝ in 𝓝[>] 0,v∈Ioo (0:ℝ) H := Ioo_mem_nhdsGT hH
  obtain ⟨t,ht,htW⟩ := (hsmall.and hnear).exists
  have hcurve : Continuous (fun e : ℝ=> physicalStrip hd c (t, α+e)) := by
    apply ContinuousOn.comp_continuous (continuousOn_physicalStrip hd hc)
      (continuous_const.prodMk (continuous_const.add continuous_id))
    intro e; exact ht.1
  obtain ⟨δ,hδ,hδsub⟩ := Metric.mem_nhds_iff.mp
    (hcurve.continuousAt (show W∈𝓝 (physicalStrip hd c (t,α+0)) by simpa using hWo.mem_nhds htW))
  let e := min E δ / 2
  have he : 0<e := half_pos (lt_min hE hδ)
  have heE : e<E := (half_lt_self (lt_min hE hδ)).trans_le (min_le_left _ _)
  have heδ : e<δ := (half_lt_self (lt_min hE hδ)).trans_le (min_le_right _ _)
  exact ⟨t,ht,e,⟨he,heE⟩,hδsub (by simpa [Real.dist_eq,abs_of_pos he] using heδ)⟩

/-- If the source angle is in one of the two angular sides (including
its left endpoint), and its nth image is the characteristic left angle,
the true backward source contains a point in the corresponding physical
side whose actual image lies in the open truncated characteristic sector. -/
theorem actual_backward_sector_sample {d n : ℕ} (hd : 2≤d)
    {c p q : ℂ} (hc : c∈multibrotSet d) {α A B cap L R : ℝ}
    (hAB : A<B) (hcap : 0<cap) (hαL : L≤α) (hαR : α<R)
    (hland : Tendsto (fun u=>physicalStrip hd c (u,α)) (𝓝[>] 0) (𝓝 p))
    (hlandA : Tendsto (fun u=>physicalStrip hd c (u,A)) (𝓝[>] 0) (𝓝 q))
    (hlandB : Tendsto (fun u=>physicalStrip hd c (u,B)) (𝓝[>] 0) (𝓝 q))
    (hB1 : B<A+1) (j : ℤ) (hAng : (d:ℝ)^n*α=A+j)
    {V : Set ℂ} (hVo : IsOpen V) (hp : (criticalIter d c)^[n] p∈V) :
    ∃ z∈connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' V) p ∩
          (((criticalIter d c)^[n]) ⁻¹' sectorBelow hd c A B cap q),
      z∈exteriorSector hd c L R := by
  let D : ℝ := (d:ℝ)^n
  have hD : 0<D := by dsimp [D]; positivity
  let W := connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' V) p
  have hWo : IsOpen W := (hVo.preimage (return_continuous d c n)).connectedComponentIn
  have hpW : p∈W := mem_connectedComponentIn hp
  obtain ⟨t,ht,e,he,hzW⟩ := actual_right_ray_sample hd hc (div_pos hcap hD)
    (lt_min (sub_pos.mpr hαR) (div_pos (sub_pos.mpr hAB) hD)) hland hWo hpW
  let z := physicalStrip hd c (t,α+e)
  have htd : 0<D*t := mul_pos hD ht.1
  have htdCap : D*t<cap := by
    have hh := (lt_div_iff₀ hD).mp ht.2
    rwa [mul_comm] at hh
  have heR : e<R-α := he.2.trans_le (min_le_left _ _)
  have heAB : e<(B-A)/D := he.2.trans_le (min_le_right _ _)
  have hαE : α+e∈Ioo L R := ⟨by linarith [he.1],by linarith⟩
  have heB : D*e<B-A := by
    have hh := (lt_div_iff₀ hD).mp heAB
    rwa [mul_comm] at hh
  have hθ : A+D*e∈Ioo A B := ⟨by linarith [mul_pos hD he.1],by linarith⟩
  have hmap : (criticalIter d c)^[n] z=physicalStrip hd c (D*t,A+D*e) := by
    change (criticalIter d c)^[n] (physicalStrip hd c (t,α+e))=_
    rw [physicalStrip_iterate hd hc ht.1]
    change physicalStrip hd c (D*t,D*(α+e))=_
    rw [mul_add,show D*α=A+j from hAng,show A+(j:ℝ)+D*e=A+D*e+j by ring,physical_turn]
  obtain ⟨_,_,_,_,hEU,_⟩ :=
    dynamical_ray_pair_two_components hd hc hAB hB1 hlandA hlandB
  refine ⟨z,⟨hzW,?_⟩,⟨(t,α+e),⟨ht.1,hαE⟩,rfl⟩⟩
  change (criticalIter d c)^[n] z∈sectorBelow hd c A B cap q
  rw [hmap]
  refine ⟨hEU ⟨(D*t,A+D*e),⟨htd,hθ⟩,rfl⟩,?_⟩
  change greenPotential d c (physicalStrip hd c (D*t,A+D*e))<cap
  rw [physicalStrip_green hd hc htd]
  exact htdCap

end GeneralMultibrot.ActualSectorSample
