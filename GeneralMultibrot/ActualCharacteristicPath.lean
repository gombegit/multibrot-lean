/-
Actual compact reference path in the characteristic sector, and actual
closure of the low raw sector along its two marked boundary rays. These
are the ingredients for finite disk/tube capture and no-filling escape.
-/
module
public import GeneralMultibrot.ActualRawSectorTarget
@[expose] public section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualRawSectorTarget
open GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation
namespace GeneralMultibrot.ActualCharacteristicPath
set_option maxHeartbeats 1000000

theorem actual_reference_path {d : ℕ} (hd : 2≤d) {c q : ℂ}
    (hc : c∈multibrotSet d) {A B H : ℝ} (hAB : A<B)
    (hB1 : B<A+1) (hH : 0<H)
    (hlandA : Tendsto (fun u=>physicalStrip hd c (u,A)) (𝓝[>] 0) (𝓝 q))
    (hlandB : Tendsto (fun u=>physicalStrip hd c (u,B)) (𝓝[>] 0) (𝓝 q))
    (hcU : c∈connectedComponentIn (actualClosedRay hd c A q ∪ actualClosedRay hd c B q)ᶜ
      (physicalStrip hd c (1,(A+B)/2))) :
    ∃ P : Set ℂ,IsCompact P ∧ IsPreconnected P ∧ c∈P ∧
      (∃ z∈P,H≤greenPotential d c z) ∧
      P⊆connectedComponentIn (actualClosedRay hd c A q ∪ actualClosedRay hd c B q)ᶜ
      (physicalStrip hd c (1,(A+B)/2)) := by
  let U := connectedComponentIn (actualClosedRay hd c A q ∪ actualClosedRay hd c B q)ᶜ
    (physicalStrip hd c (1,(A+B)/2))
  obtain ⟨hUo,_,_,_,hEU,_⟩ := dynamical_ray_pair_two_components hd hc hAB hB1 hlandA hlandB
  let z := physicalStrip hd c (H,(A+B)/2)
  have hzU : z∈U := hEU ⟨(H,(A+B)/2),⟨hH,⟨by linarith,by linarith⟩⟩,rfl⟩
  have hUc : IsConnected U := ⟨⟨c,hcU⟩,isPreconnected_connectedComponentIn⟩
  have hj := (hUo.isConnected_iff_isPathConnected.mp hUc).joinedIn c hcU z hzU
  let γ := hj.somePath
  let P := range γ
  have hcP : c∈P := ⟨0,γ.source⟩
  have hzP : z∈P := ⟨1,γ.target⟩
  refine ⟨P,isCompact_range γ.continuous,(isConnected_range γ.continuous).isPreconnected,hcP,
    ⟨z,hzP,?_⟩,?_⟩
  · change H≤greenPotential d c (physicalStrip hd c (H,(A+B)/2))
    rw [physicalStrip_green hd hc hH]
  · exact range_subset_iff.mpr hj.somePath_mem

/-- Each positive boundary point below cap, and the landing itself,
belongs to the closure of the actual lower characteristic sector. -/
theorem actual_raw_sector_boundary_closure {d : ℕ} (hd : 2≤d) {c q : ℂ}
    (hc : c∈multibrotSet d) {A B H : ℝ} (hAB : A<B)
    (hB1 : B<A+1) (hH : 0<H)
    (hlandA : Tendsto (fun u=>physicalStrip hd c (u,A)) (𝓝[>] 0) (𝓝 q))
    (hlandB : Tendsto (fun u=>physicalStrip hd c (u,B)) (𝓝[>] 0) (𝓝 q)) :
    q∈closure (sectorBelow hd c A B H q) ∧
    (∀ v∈Ioo 0 H,physicalStrip hd c (v,A)∈closure (sectorBelow hd c A B H q)) ∧
    (∀ v∈Ioo 0 H,physicalStrip hd c (v,B)∈closure (sectorBelow hd c A B H q)) := by
  let R := sectorBelow hd c A B H q
  obtain ⟨_,_,_,_,hEU,_⟩ := dynamical_ray_pair_two_components hd hc hAB hB1 hlandA hlandB
  have hbound (v : ℝ) (hv : v∈Ioo 0 H) (θ : ℝ) (hθ : θ∈Icc A B) :
      physicalStrip hd c (v,θ)∈closure R := by
    let φ := fun a : ℝ=>physicalStrip hd c (v,a)
    have hφ : Continuous φ :=
      (continuousOn_physicalStrip hd hc).comp_continuous (continuous_const.prodMk continuous_id)
        (fun _ => hv.1)
    have hI : θ∈closure (Ioo A B) := by rwa [closure_Ioo hAB.ne]
    have hIm : φ '' Ioo A B⊆R := by
      rintro _ ⟨a,ha,rfl⟩
      refine ⟨hEU ⟨(v,a),⟨hv.1,ha⟩,rfl⟩,?_⟩
      change greenPotential d c (physicalStrip hd c (v,a))<H
      rw [physicalStrip_green hd hc hv.1]; exact hv.2
    exact closure_mono hIm (image_closure_subset_closure_image hφ ⟨θ,hI,rfl⟩)
  have hA : ∀ v∈Ioo 0 H,physicalStrip hd c (v,A)∈closure R :=
    fun v hv=>hbound v hv A ⟨le_rfl,hAB.le⟩
  have hB : ∀ v∈Ioo 0 H,physicalStrip hd c (v,B)∈closure R :=
    fun v hv=>hbound v hv B ⟨hAB.le,le_rfl⟩
  have hsmall : ∀ᶠ v : ℝ in 𝓝[>] 0,v∈Ioo (0:ℝ) H := Ioo_mem_nhdsGT hH
  have hq := isClosed_closure.mem_of_tendsto hlandA (hsmall.mono hA)
  exact ⟨hq,hA,hB⟩

end GeneralMultibrot.ActualCharacteristicPath
