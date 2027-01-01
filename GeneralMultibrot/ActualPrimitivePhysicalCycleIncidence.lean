/- The literal pulled Jordan collars around all corrected compact
phases force actual intermediate orbit images into the corresponding
components. Disjointness is proved from the true canonical lower
halves and exact mark labels, rather than assumed global phase
matching. -/
module
public import GeneralMultibrot.ActualPrimitivePulledPhaseTrapping
public import GeneralMultibrot.ActualPrimitiveFixedHeightCollar
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualPrimitivePulledPhaseTrapping
open GeneralMultibrot.ActualPrimitiveFixedHeightCollar
namespace GeneralMultibrot.ActualPrimitivePhysicalCycleIncidence
set_option maxHeartbeats 2700000

theorem actual_physical_cycle_incidence {p:ℕ}(hp:0<p)
    {F:ℂ→ℂ}(hF:Continuous F){K U:Fin p→Set ℂ}{Y V:Set ℂ}
    {N:Option (Fin p)→Filter ℂ}{P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
    (H:Sys Y N P h)
    (hDis:∀i j:Fin p,i≠j→Disjoint (K i) (K j))
    (hY:∀i:Fin p,Y⊆(K i)ᶜ)
    (hUJ:∀i:Fin p,TauCeti.IsJordanDomain (U i))
    (hVo:IsOpen V)(hKU:∀i:Fin p,K i⊆U i)
    (hKnon:(K ⟨0,hp⟩).Nonempty)
    (hCycle:∀i:Fin p,F^[i.val] ''K ⟨0,hp⟩=K i)
    (hReturn:∀i:Fin p,MapsTo (F^[p-i.val]) (U i) V)
    (hFront:∀i:Fin p,∀z∈frontier (U i),F^[p-i.val] z∉V)
    (hULow:∀i:Fin p,U i⊆K i∪P (some i) '' S (h (some i)/2))
    (hVLow:V⊆K ⟨0,hp⟩∪P (some ⟨0,hp⟩) '' S (h (some ⟨0,hp⟩)/2)):
    (∀i:Fin p,F^[i.val] ''U ⟨0,hp⟩⊆U i)∧
      ∀i:ℕ,0 < i→i < p→Disjoint (F^[i] ''U ⟨0,hp⟩) V:=by
  let i₀:Fin p:=⟨0,hp⟩
  have hR:MapsTo (F^[p]) (U i₀) V:=by simpa[i₀] using hReturn i₀
  obtain ⟨z,hz⟩:=hKnon
  have hImgs:∀i:Fin p,F^[i.val] ''U i₀⊆U i:=by
    intro i
    have hzK:F^[i.val] z∈K i:=hCycle i ▸ mem_image_of_mem _ hz
    exact actual_pulled_phase_trapping hF i.isLt.le (hUJ i₀).isConnected.isPreconnected
      (hUJ i).isOpen hVo ⟨z,hKU i₀ hz,hKU i hzK⟩ hR (hFront i)
  refine ⟨hImgs,?_⟩
  intro i hi hip
  let j:Fin p:=⟨i,hip⟩
  have hji:j≠i₀:=fun he=>hi.ne' (congrArg Fin.val he)
  apply disjoint_left.2
  intro w hw hv
  have hwU:=hULow j (hImgs j hw)
  have hwV:=hVLow hv
  rcases hwU with hwK|⟨u,hu,rfl⟩
  · rcases hwV with hwK₀|⟨v,hv,he⟩
    · exact disjoint_left.1 (hDis j i₀ hji) hwK hwK₀
    · rw[←he] at hwK
      exact hY j ((H.af (some i₀)).maps (half_sub (H.pos (some i₀)) hv)) hwK
  · rcases hwV with hwK₀|⟨v,hv,he⟩
    · exact hY i₀ ((H.af (some j)).maps (half_sub (H.pos (some j)) hu)) hwK₀
    · exact hji (Option.some.inj (actual_sys_half_distinct H hu hv he.symm))
end GeneralMultibrot.ActualPrimitivePhysicalCycleIncidence
