/- The exact compressed one-step physical realization in the two
chosen actual embedded lag disks. The inclusion (NOT proper
return) is compared using a SINGLE actual common earlier cap
anchor, never the false assumption that the whole inflated cap
maps into the earlier compact. The return uses its genuine
d-cover commute. Every physical subset of each actual compact
has exact contact reflection. Source recovery pending checking. -/
module
public import GeneralMultibrot.ActualALLagH1ModelRegistry
public import GeneralMultibrot.ActualALActualGateStarRepresentative
public import GeneralMultibrot.ActualALAllTimeCuspProjection
public import GeneralMultibrot.ActualDLH4ReferenceInclusion
public import GeneralMultibrot.ActualDLH4ActualInclusionDomain
public import GeneralMultibrot.ActualDLH4SelectedEmbeddedHost

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualNestedFilledEndInclusion GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualFilledReturnCommutation GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualALPhysicalMarkedEndSystem
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 3400000

variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
    {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N:ℕ}(A:PhysicalLagContext G V A₀ N)

theorem actual_H4_any_time_embedded_inclusion (t:ℕ)(Lt:LagEmbeddedDisk A t)(L₀:LagEmbeddedDisk A 0):
    MapsTo (A.time.incAt 0 t (Nat.zero_le _)).G (Lt.O A) (L₀.O A)∧
      ∀z:Lt.O A,(A.time.incAt 0 t (Nat.zero_le _)).G z.val=
        (L₀.homeo.symm ⟨Lt.homeo z,lag_physical_disk_nested A t (Lt.homeo z).2⟩:ℂ):=by
  classical
  let W:=A.time.incAt 0 t (Nat.zero_le _)
  let B₀:=A.time.A 0
  let B₁:=A.time.A t
  let lagDisk:=Lt.O A
  let k:lagDisk→lagPhysicalDisk A 0:=fun z=>⟨Lt.homeo z,lag_physical_disk_nested A t (Lt.homeo z).2⟩
  let f:lagDisk→ℂ:=fun z=>L₀.homeo.symm (k z)
  let F:ℂ→ℂ:=fun z=>if hz:z∈lagDisk then f ⟨z,hz⟩ else 0
  have hk:Continuous k:=(continuous_subtype_val.comp Lt.homeo.continuous).subtype_mk _
  have hf:Continuous f:=continuous_subtype_val.comp (L₀.homeo.symm.continuous.comp hk)
  have hF:ContinuousOn F lagDisk:=continuousOn_iff_continuous_domRestrict.mpr (hf.congr (fun z=>by simp [F,z.2]))
  have hFm:MapsTo F lagDisk (L₀.O A):=by
    intro z hz
    simp only [F,dif_pos hz,f]
    exact (L₀.homeo.symm (k ⟨z,hz⟩)).2
  have hRel:∀z∈lagDisk,B₀.Q (W.G z)=B₀.Q (F z):=by
    intro z hz
    rw [W.rel _ (Lt.subO A hz)]
    simp only [F,dif_pos hz]
    change B₁.Q z=B₀.Q (L₀.homeo.symm (k ⟨z,hz⟩))
    rw [←L₀.proj,L₀.homeo.apply_symm_apply]
    exact (Lt.proj ⟨z,hz⟩).symm
  obtain ⟨x,hx⟩:=(G.K_geometry 0).2.2.2.nonempty
  have hx':x∈G.K t:=G.nested_caps (by omega) hx
  let z:=B₁.H x
  have hzC:z∈B₁.C:=B₁.HC ▸ mem_image_of_mem B₁.H hx'
  have hzI:z∈lagDisk:=Lt.cap hzC
  have hWC:W.G z∈B₀.C:=W.cap (mem_image_of_mem _ hx)
  have hxQ:(Lt.homeo ⟨z,hzI⟩:ℂ)=x:=(Lt.proj _).trans (B₁.QH (B₁.KV hx'))
  have hkx:(k ⟨z,hzI⟩:ℂ)=x:=hxQ
  have hFC:F z∈B₀.C:=by
    simp only [F,dif_pos hzI]
    change (L₀.homeo.symm (k ⟨z,hzI⟩):ℂ)∈B₀.C
    rw [L₀.inverse_cap A (hkx.symm ▸ hx) (k ⟨z,hzI⟩).2,hkx]
    exact B₀.HC ▸ mem_image_of_mem _ hx
  have hEq:=actual_filled_marked_compositions_equal B₀ (Lt.connO A)
    (W.diff.continuousOn.mono (Lt.subO A)) hF
    (W.maps.mono (Lt.subO A) subset_rfl) hRel hzI hWC hFC
  refine ⟨fun z hz=>(hEq hz).symm ▸ hFm hz,fun z=>?_⟩
  rw[hEq z.property]
  simp [F,f,k,z.property]


/-- Actual whole low collar enters the selected original physical host
through the true embedded inclusion. The inflated compact may extend
beyond K₀; only its actual containment in K_t is used. -/
theorem actual_H4_any_time_low_host
    {T':BoundedTower hd E A.support.a b}{i:ℕ}(M:RelativeLagModel A i T')
    (R:RelativePhysicalMarkGeometry A M)(U:RelativeFineTimeData A M 1)
    (C₀:CoarseMarkAtlas A M R)(C₁:ArbitraryTimeFineMarkAtlas A M R 1 U)
    (L₀:LagEmbeddedDisk A 0)(L₁:LagEmbeddedDisk A 1)
    (Z:LagH1EndAtlas A M R U C₀ C₁ L₀ L₁)
    (t:ℕ)(Lt:LagEmbeddedDisk A t)(D:RelativeFineTimeData A M t)
    (k:Fin (towerPeriod 1 T'.relative (i+1)))
    {Ephys:Set ℂ}{P:ℂ→ℂ}{h:ℝ}
    (Bend:AF (actualSewnFineDomain A M t D) (𝓝ˢ ((A.time.A t).H '' Ephys)) P h)
    (hE:Ephys⊆G.K t)
    (hHost:Ephys⊆A.support.J.symm '' cell d hd A.support.a (M.Z i).X
      (lagModelHeight A) ((M.Z i).cell.sample k)):
    ∃r∈Ioo 0 h,∀z∈S r,(A.time.incAt 0 t (Nat.zero_le _)).G (P z)∈
      (Z.D₀.emb ''(A.support.J.symm ''cell d hd A.support.a (M.Z i).X
        (lagModelHeight A) ((M.Z i).cell.sample k)))\(A.time.A 0).H ''relativeCoarsePhysical A M k:=by
  let Ω:=A.support.J.symm '' cell d hd A.support.a (M.Z i).X
      (lagModelHeight A) ((M.Z i).cell.sample k)
  let Q:=(A.time.A t).Q
  let V:=Lt.O A∩Q⁻¹'Ω
  have hΩ:IsOpen Ω:=A.support.J.symm.isOpenMap _ ((M.Z i).cell.jordan k).isOpen
  have hV:IsOpen V:=((A.time.A t).Qdiff.continuousOn.mono (Lt.subO A)).isOpen_inter_preimage Lt.openO hΩ
  have hEV:(A.time.A t).H ''Ephys⊆V:=by
    rintro _ ⟨u,hu,rfl⟩
    refine ⟨Lt.cap ((A.time.A t).HC ▸ mem_image_of_mem _ (hE hu)),?_⟩
    change ((A.time.A t).Q ∘ (A.time.A t).H) u∈Ω
    rw [(A.time.A t).QH ((A.time.A t).KV (hE hu))]
    exact hHost hu
  obtain ⟨r,hr,hLow⟩:=actual_H4_fine_low_physical Bend (hV.mem_nhdsSet.mpr hEV)
    (show V∩actualSewnFineDomain A M t D⊆V from inter_subset_left)
  refine ⟨r,hr,?_⟩
  intro z hz
  have hV':P z∈V:=hLow z hz
  have hΩ':Q (P z)∈Ω:=hV'.2
  have hI:= (actual_H4_any_time_embedded_inclusion A t Lt L₀).1 hV'.1
  have hEq:(A.time.incAt 0 t (Nat.zero_le _)).G (P z)=Z.D₀.emb (Q (P z)):=by
    unfold Q
    rw [←(A.time.incAt 0 t (Nat.zero_le _)).rel _ (Lt.subO A hV'.1)]
    exact (Z.D₀.inv _ hI).symm
  have hX:z∈S h:=⟨hz.1,hz.2.trans hr.2⟩
  have hY:=actual_H4_actual_inclusion_domain A M t D (Bend.maps hX)
  exact ⟨hEq.symm ▸ mem_image_of_mem _ hΩ',fun hK=>hY.2
    (image_mono (subset_iUnion (relativeCoarsePhysical A M) k : relativeCoarsePhysical A M k⊆relativeCoarseUnion A M) hK)⟩

end GeneralMultibrot.ActualALMeasuredSelection
