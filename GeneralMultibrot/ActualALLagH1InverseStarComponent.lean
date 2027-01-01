/- Actual physical inverse-star component → actual original
normalized polynomial inverse-star component. The complete
proper-return preimage of the smaller embedded target disk is
the same embedded source, so the physical projection is
injective ONLY on the proved relevant component. All source
sheets are retained. A literal registry center maps to the
true model inverse of the *same* selected old star center.
Source recovery awaiting fresh checking. -/
module
public import GeneralMultibrot.ActualALLagH1PhysicalStarChart
public import GeneralMultibrot.ActualALLagCompleteEmbeddedReturn

@[expose] public section
open Set Filter Topology Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualPeriodicPhysicalFullTower GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualDLFilledPrunedTreeCover
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 4400000

theorem actual_AL_component_image_inverse {α β:Type*}[TopologicalSpace α][TopologicalSpace β]
    {S₀:Set α}{T₀:Set β}{f:α→β}{r:β→α}
    (hF:MapsTo f S₀ T₀)(hR:MapsTo r T₀ S₀)
    (hf:ContinuousOn f S₀)(hr:ContinuousOn r T₀)
    (hRF:∀z∈S₀,r (f z)=z)(hFR:∀z∈T₀,f (r z)=z){z:α}(hz:z∈S₀):
    f '' connectedComponentIn S₀ z=connectedComponentIn T₀ (f z):=by
  let C:=connectedComponentIn S₀ z
  let D:=connectedComponentIn T₀ (f z)
  have hC:C⊆S₀:=connectedComponentIn_subset _ _
  have hD:D⊆T₀:=connectedComponentIn_subset _ _
  have hFConn:IsPreconnected (f '' C):=isPreconnected_connectedComponentIn.image _ (hf.mono hC)
  have hRConn:IsPreconnected (r '' D):=isPreconnected_connectedComponentIn.image _ (hr.mono hD)
  have hFsub:f '' C⊆D:=hFConn.subset_connectedComponentIn (mem_image_of_mem _ (mem_connectedComponentIn hz))
    (by rintro _ ⟨w,hw,rfl⟩;exact hF (hC hw))
  have hRsub:r '' D⊆C:=hRConn.subset_connectedComponentIn
    ((hRF z hz) ▸ mem_image_of_mem r (mem_connectedComponentIn (hF hz)))
    (by rintro _ ⟨w,hw,rfl⟩;exact hR (hD hw))
  refine hFsub.antisymm ?_
  intro w hw
  exact ⟨r w,hRsub (mem_image_of_mem _ hw),hFR w (hD hw)⟩

variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
    {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}(A:PhysicalLagContext G V A₀ N)
    {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A i T')
    (R:RelativePhysicalMarkGeometry A M)(U:RelativeFineTimeData A M 1)
    (C₀:CoarseMarkAtlas A M R)(C₁:ArbitraryTimeFineMarkAtlas A M R 1 U)
    (L₀:LagEmbeddedDisk A 0)(L₁:LagEmbeddedDisk A 1)
    (Z:LagH1EndAtlas A M R U C₀ C₁ L₀ L₁)

local notation "J₀"=>A.support.J
local notation "B₀"=>A.time.A 0
local notation "g"=>criticalIter d A.support.a
local notation "n"=>towerPeriod base T.q (j+1)

/-- Index transport changes only the arithmetic time name. -/
theorem actual_AL_lag_embedded_return_exact_at {k s l:ℕ}(hl:l=k+s)
    (L:LagEmbeddedDisk A l)(M₀:LagEmbeddedDisk A k)
    (B:MarkedReturn (A.time.A l) (A.time.A k) ((criticalIter d c)^[n*s]) (d^s)):
    ((A.time.A l).D∩B.G⁻¹'(M₀.O A)=L.O A)∧MapsTo B.G (L.O A) (M₀.O A):=by
  subst l
  exact ⟨actual_AL_lag_embedded_return_exact A k s L M₀ B,
    (actual_AL_lag_embedded_return_transport A k s L M₀ B).1⟩

theorem actual_AL_lag_H1_inverse_star_component (t:ℕ)(Lt:LagEmbeddedDisk A t)
    (Ret:MarkedReturn (A.time.A t) B₀ ((criticalIter d c)^[n*t]) (d^t))
    {Δ:Set ℂ}(hΔ:Δ⊆lagModelDisk A 0)
    (hΩ:Z.D₀.emb '' ((A.support.J).symm '' Δ)⊆(A.time.A 0).D\(A.time.A 0).H ''relativeCoarseUnion A M)
    {z x:ℂ}
    (hz:z∈(A.time.A t).D\((A.time.A t).H '' relativeTimeObstacle A M t))
    (hx:x∈Δ)(hCenter:Ret.G z=Z.D₀.emb ((A.support.J).symm x)):
    let Ω:=Z.D₀.emb '' ((A.support.J).symm '' Δ)
    let X:=(A.time.A t).D\((A.time.A t).H ''relativeTimeObstacle A M t)
    let S₀:=X∩Ret.G⁻¹'Ω
    let S₁:=(g^[t])⁻¹'Δ
    let P:=J₀∘(A.time.A t).Q
    let W:=connectedComponentIn S₀ z
    z∈S₀∧S₀⊆Lt.O A∧BijOn P S₀ S₁∧
    P '' W=connectedComponentIn S₁ (P z)∧g^[t] (P z)=x:=by
  classical
  intro Ω X S₀ S₁ P W
  let Bt:=A.time.A t
  let f:=((criticalIter d c)^[n*t])
  have hΩphy:(A.support.J).symm '' Δ⊆lagPhysicalDisk A 0:=by
    rintro _ ⟨y,hy,rfl⟩
    change J₀ ((A.support.J).symm y)∈lagModelDisk A 0
    rw [(A.support.J).apply_symm_apply]
    exact hΔ hy
  have hΩO:Ω⊆L₀.O A:=by
    rintro _ ⟨y,hy,rfl⟩
    rw [←Z.D₀.target]
    exact Z.D₀.emb.map_source (Z.D₀.source.symm ▸ hΩphy hy)
  obtain ⟨hRexact,hRmaps⟩:=actual_AL_lag_embedded_return_exact_at A (k:=0) (s:=t) (l:=t)
    (Nat.zero_add t).symm Lt L₀ Ret
  have hSO:S₀⊆Lt.O A:=by
    intro w hw
    rw [←hRexact]
    exact ⟨hw.1.1,hΩO hw.2⟩
  have hConj(w:ℂ)(hw:w∈lagPhysicalDisk A t):J₀ (f w)=g^[t] (J₀ w):=by
    exact (actual_lag_disk_return A 0 t).2 w (by simpa only [Nat.zero_add] using hw)
  have hRet(v:ℂ)(hv:v∈Bt.D):(A.time.A 0).Q (Ret.G v)=f (Bt.Q v):=Ret.rel v hv
  have hMap:MapsTo P S₀ S₁:=by
    intro u hu
    obtain ⟨v,⟨y,hy,rfl⟩,he⟩:=(show Ret.G u∈Ω from hu.2)
    have hyV:(A.support.J).symm y∈lagPhysicalDisk A 0:=hΩphy (mem_image_of_mem _ hy)
    have he':Ret.G u=Z.D₀.emb ((A.support.J).symm y):=he.symm
    have hQ:(A.time.A 0).Q (Ret.G u)=(A.support.J).symm y:=by rw [he',Z.D₀.rel _ hyV]
    change g^[t] (J₀ (Bt.Q u))∈Δ
    rw [←hConj _ (Lt.bij.mapsTo (hSO hu)),←hRet _ hu.1.1,hQ,(A.support.J).apply_symm_apply]
    exact hy
  have hScaled:S₁⊆lagModelDisk A t:=by
    intro y hy
    have hev:greenPotential d A.support.a (g^[t] y)<lagModelHeight A/(d:ℝ)^0:=hΔ hy
    rw [greenPotential_iterate d hd,pow_zero,div_one] at hev
    change greenPotential d A.support.a y<lagModelHeight A/(d:ℝ)^t
    exact (lt_div_iff₀ (pow_pos (by positivity) _)).2 (by simpa only [mul_comm] using hev)
  have hV(y:ℂ)(hy:y∈lagModelDisk A t):(A.support.J).symm y∈lagPhysicalDisk A t:=by
    change J₀ ((A.support.J).symm y)∈lagModelDisk A t
    rwa [(A.support.J).apply_symm_apply]
  let r:ℂ→ℂ:=fun y=>if hy:y∈lagModelDisk A t then (Lt.homeo.symm ⟨(A.support.J).symm y,hV y hy⟩:ℂ) else 0
  have hRO(y:ℂ)(hy:y∈lagModelDisk A t):r y∈Lt.O A:=by
    dsimp only [r]
    rw [dif_pos hy]
    exact (Lt.homeo.symm ⟨(A.support.J).symm y,hV y hy⟩).2
  have hRQ(y:ℂ)(hy:y∈lagModelDisk A t):Bt.Q (r y)=(A.support.J).symm y:=by
    dsimp only [r,Bt]
    rw [dif_pos hy,←Lt.proj,Lt.homeo.apply_symm_apply]
  have hPReturn:Bt.D∩Ret.G⁻¹'((A.time.A 0).H ''relativeCoarseUnion A M)=Bt.H ''relativeTimeObstacle A M t:=
    actual_filled_cap_pruned_preimage_eq Bt B₀ Ret (relativeCoarseUnion_sub A M)
  have hR:MapsTo r S₁ S₀:=by
    intro y hy
    have hyD:=hScaled hy
    have hrO:=hRO y hyD
    have hrD:=Lt.subO A hrO
    have hrRet:Ret.G (r y)∈L₀.O A:=hRmaps hrO
    let q:=Z.D₀.emb ((A.support.J).symm (g^[t] y))
    have hq: q∈Ω:=mem_image_of_mem _ (mem_image_of_mem _ hy)
    have hqV:(A.support.J).symm (g^[t] y)∈lagPhysicalDisk A 0:=hΩphy (mem_image_of_mem _ hy)
    have hSame:Ret.G (r y)=q:=by
      apply L₀.bij.injOn hrRet (hΩO hq)
      rw [Ret.rel _ hrD,hRQ _ hyD,Z.D₀.rel _ hqV]
      apply (A.support.J).injective
      rw [hConj _ (hV _ hyD),(A.support.J).apply_symm_apply,(A.support.J).apply_symm_apply]
    refine ⟨⟨hrD,?_⟩,by change Ret.G (r y) ∈ Ω;rw [hSame];exact hq⟩
    intro hrBad
    have hIn:r y∈Bt.D∩Ret.G⁻¹'((A.time.A 0).H ''relativeCoarseUnion A M):=by
      rw [hPReturn];exact hrBad
    have hBad:Ret.G (r y)∈(A.time.A 0).H ''relativeCoarseUnion A M:=hIn.2
    exact (hΩ hq).2 (hSame ▸ hBad)
  have hFR:∀y∈S₁,P (r y)=y:=by
    intro y hy
    change J₀ (Bt.Q (r y))=y
    rw [hRQ _ (hScaled hy),(A.support.J).apply_symm_apply]
  have hRF:∀u∈S₀,r (P u)=u:=by
    intro u hu
    have hO:=hSO hu
    have hV':P u∈lagModelDisk A t:=Lt.bij.mapsTo hO
    apply Lt.bij.injOn (hRO _ hV') hO
    rw [hRQ _ hV']
    exact (A.support.J).symm_apply_apply _
  have hf:ContinuousOn P S₀:=(A.support.J).continuous.continuousOn.comp
    (Bt.Qdiff.continuousOn.mono (hSO.trans (Lt.subO A))) (fun _ _=>mem_univ _)
  let v:S₁→lagPhysicalDisk A t:=fun y=>⟨(A.support.J).symm y,hV _ (hScaled y.2)⟩
  have hv:Continuous v:=((A.support.J).symm.continuous.comp continuous_subtype_val).subtype_mk _
  have hr:ContinuousOn r S₁:=continuousOn_iff_continuous_domRestrict.mpr
    ((continuous_subtype_val.comp (Lt.homeo.symm.continuous.comp hv)).congr (fun y=>by simp [r,hScaled y.2,v]))
  have hz':z∈S₀:=⟨hz,by change Ret.G z ∈ Ω;rw [hCenter];exact mem_image_of_mem _ (mem_image_of_mem _ hx)⟩
  have hBij:BijOn P S₀ S₁:=⟨hMap,fun u hu v hv he=>by rw [←hRF u hu,←hRF v hv,he],
    fun y hy=>⟨r y,hR hy,hFR y hy⟩⟩
  have hEq:=actual_AL_component_image_inverse hMap hR hf hr hRF hFR hz'
  refine ⟨hz',hSO,hBij,hEq,?_⟩
  have hxV:(A.support.J).symm x∈lagPhysicalDisk A 0:=hΩphy (mem_image_of_mem _ hx)
  change g^[t] (J₀ (Bt.Q z))=x
  rw [←hConj _ (Lt.bij.mapsTo (hSO hz')),←hRet _ hz.1,hCenter,Z.D₀.rel _ hxV,(A.support.J).apply_symm_apply]

end GeneralMultibrot.ActualALMeasuredSelection
