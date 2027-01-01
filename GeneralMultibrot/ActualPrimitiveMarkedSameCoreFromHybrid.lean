/- Actual same-core uniqueness for two marked degree-d returns of
the same original critical polynomial and same period. A single
genuine straightening chart of one return is enough. The comparison
uses no MLC, combinatorial pinning or global injectivity of tuning. -/
module
public import GeneralMultibrot.ActualPrimitiveMarkedSameCore
public import GeneralMultibrot.ActualPrimitiveModelConnectednessPrinciple
public import GeneralMultibrot.ActualPrimitiveWeakGreenTrap
public import GeneralMultibrot.ActualJuliaConnectivity
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot
open GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualLittleFillProperties
open GeneralMultibrot.ActualPrimitiveMarkedSameCore
open GeneralMultibrot.ActualPrimitiveWeakGreenTrap
open GeneralMultibrot.ActualPrimitiveModelConnectednessPrinciple
namespace GeneralMultibrot.ActualPrimitiveMarkedSameCoreFromHybrid
set_option maxHeartbeats 3500000

theorem actual_same_marked_core_from_one_hybrid {d p:ℕ}(hd:2≤d)(hp:0<p){c y:ℂ}
    (hc:c∈multibrotSet d)(hy:y∈multibrotSet d)
    (R₁ R₂:MarkedReturnData d p c)(H:ℂ≃ₜℂ)
    (hH:H ''littleFill R₁.L=filledJuliaSet d y)
    {N:Set ℂ}(hN:IsOpen N)(hKN:littleFill R₁.L⊆N)
    (hConj:∀z∈N,H (((criticalIter d c)^[p]) z)=criticalIter d y (H z)):
    littleFill R₁.L=littleFill R₂.L:=by
  let K₁:=littleFill R₁.L
  let K₂:=littleFill R₂.L
  let K:=filledJuliaSet d c
  let C:=H ''K
  let L:=H ''K₂
  have hC:IsCompact C:=(isCompact_filledJuliaSet hd c).image H.continuous
  have hCf:IsPreconnected Cᶜ:=by
    change IsPreconnected (H ''K)ᶜ
    rw [←H.image_compl]
    exact (filledJuliaSet_compl_connected hd c).isPreconnected.image H H.continuous.continuousOn
  obtain ⟨hK₂,hK₂c,hK₂f,_⟩:=actual_little_fill_geometry hd hp R₂.L
    R₂.component R₂.bounded R₂.full R₂.skip R₂.zero
  have hL:IsCompact L:=hK₂.image H.continuous
  have hLc:IsPreconnected L:=hK₂c.image H H.continuous.continuousOn
  have hLf:IsPreconnected Lᶜ:=by
    change IsPreconnected (H ''K₂)ᶜ
    rw [←H.image_compl]
    exact hK₂f.image H H.continuous.continuousOn
  have hK₁K:K₁⊆K:=by
    intro z hz
    apply littleCycle_subset_filled hp R₁.L
    exact mem_littleCycle.2 ⟨0,hp,z,hz,by simp⟩
  have hK₂K:K₂⊆K:=by
    intro z hz
    apply littleCycle_subset_filled hp R₂.L
    exact mem_littleCycle.2 ⟨0,hp,z,hz,by simp⟩
  have hKC:filledJuliaSet d y⊆C:=hH ▸ image_mono hK₁K
  have hLC:L⊆C:=image_mono hK₂K
  have hFr:frontier K₁⊆frontier K:=by
    intro z hz
    have hzK₁:z∈K₁:=(littleFill_isCompact R₁.L).isClosed.closure_subset hz.1
    refine ⟨subset_closure (hK₁K hzK₁),?_⟩
    intro hi
    exact hz.2 (littleFill_interior_at_actual_interior hd R₁.L hzK₁ hi)
  have hFront:frontier (filledJuliaSet d y)⊆frontier C:=by
    change frontier (filledJuliaSet d y)⊆frontier (H ''K)
    rw [←hH,←H.image_frontier,←H.image_frontier]
    exact image_mono hFr
  obtain ⟨h,hh,hRoom⟩:=actual_green_small_closed_cap hd H hH hN hKN
  have hD:∀z∈C,greenPotential d y z<h→criticalIter d y z∈C:=by
    rintro _ ⟨z,hz,rfl⟩ hg
    have hN':z∈N:=hRoom hg.le
    have hF:((criticalIter d c)^[p]) z∈K:=by
      rw [mem_filledJuliaSet_iff_green hd,greenPotential_iterate d hd,
        greenPotential_zero_of_mem_filled hd hz,mul_zero]
    exact hConj z hN' ▸ mem_image_of_mem H hF
  have hConn:=actual_model_connected_intersection hd hy hC hCf hL hLc hLf hKC hLC hFront hh hD
  have hEq:H ''(K₁∩K₂)=filledJuliaSet d y∩L:=by rw [image_inter H.injective,hH]
  have hConn':IsPreconnected (H ''(K₁∩K₂)):=hEq.symm ▸ hConn
  have hPhys:IsPreconnected (K₁∩K₂):=H.isPreconnected_image.mp hConn'
  exact actual_marked_same_core_of_connected_intersection hd hp R₁ R₂ hPhys
end GeneralMultibrot.ActualPrimitiveMarkedSameCoreFromHybrid
