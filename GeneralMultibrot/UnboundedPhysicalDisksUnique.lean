/- The analytic physical orbit and vertex marks are determined by Sat
itself, independently of the chosen witness Disks. Based covers may
differ by a unit rotation, which is harmless for all disk bounds. -/
module
public import GeneralMultibrot.UnboundedSibling19ActualDisk
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.ActualSibling19
open UnboundedCuspTheory (CuspDegree)
open UnboundedNearRoot.Cyc (Sat Disks diskRad sJ)
variable [Deg:CuspDegree] {C Λ:ℝ}
set_option maxHeartbeats 1200000

theorem physical_radial_analytic_unique {P F:ℂ→ℂ}
    (hP:DifferentiableOn ℂ P (ball 0 1))(hF:DifferentiableOn ℂ F (ball 0 1))
    (hEq:∀ J:ℝ,0<J→(sJ J).re<Λ→P (diskRad J)=F (diskRad J)):
    EqOn P F (ball (0:ℂ) 1):=by
  obtain ⟨J₀,hJ₀,hCap⟩:=large_real_cap (Deg:=Deg) Λ
  let J:=J₀+1
  have hJ:0<J:=by dsimp [J];linarith
  let z:ℂ:=diskRad J
  have hz:z∈ball (0:ℂ) 1:=diskRad_mem_pos hJ
  have hEv:∀ᶠ t in 𝓝[≠] J,0<t∧J₀≤t:=nhdsWithin_le_nhds
    (mem_nhds_iff.2 ⟨Ioi J₀,fun t ht=>⟨by linarith [show J₀<t from ht],ht.le⟩,isOpen_Ioi,by dsimp [J];simp⟩)
  have hT:Tendsto (fun t:ℝ=>(diskRad t:ℂ)) (𝓝[≠] J) (𝓝[≠] z):=by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(diskRad_cont_pos hJ).tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [hEv,self_mem_nhdsWithin] with t ht hne he
    exact hne (diskRad_injective_pos ht.1 hJ (Complex.ofReal_injective he))
  have hFreq:∃ᶠ y in 𝓝[≠] z,P y=F y:=hT.frequently
    (Eventually.frequently (hEv.mono fun t ht=>hEq t ht.1 (hCap t ht.2)))
  exact (hP.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq
    (hF.analyticOnNhd isOpen_ball) (convex_ball 0 1).isPreconnected hz hFreq

theorem physical_disks_unique {Z:Sat C Λ}(D E:Disks Z):
    (∀ i:ℤ,EqOn (D.W i) (E.W i) (ball (0:ℂ) 1))∧
    (∀ i:ℤ,EqOn (D.B i) (E.B i) (ball (0:ℂ) 1)) := by
  constructor
  · intro i
    exact physical_radial_analytic_unique (Λ:=Λ) (D.W_diff i) (E.W_diff i)
      (fun J hJ hs=>(D.W_eq i J hJ hs).trans (E.W_eq i J hJ hs).symm)
  · intro i
    exact physical_radial_analytic_unique (Λ:=Λ) (D.B_diff i) (E.B_diff i)
      (fun J hJ hs=>(D.B_eq i J hJ hs).trans (E.B_eq i J hJ hs).symm)

theorem physical_disks_center_unique {Z:Sat C Λ}(D E:Disks Z):
    (∀ i:ℤ,D.W i 0=E.W i 0)∧(∀ i:ℤ,D.B i 0=E.B i 0):=by
  obtain ⟨hW,hB⟩:=physical_disks_unique D E
  exact ⟨fun i=>hW i (mem_ball_self one_pos),fun i=>hB i (mem_ball_self one_pos)⟩

end GeneralMultibrot.ActualSibling19
