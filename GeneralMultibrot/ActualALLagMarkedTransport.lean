/- Complete exact marked inner end dictionary for any genuinely
chosen physical compact family inside the fixed actual lag cap.
The physical→large sewn map is analytic only on the embedded
model disk; the physical→model QC map preserves exact topological
classes/ordinary marks, not conformal widths.
Reconstructed recovery source, fresh kernel verification pending. -/
module
public import GeneralMultibrot.ActualALLagEmbeddedTransport
public import GeneralMultibrot.ActualALEmbeddedEndFamily
public import GeneralMultibrot.ActualALCompressedPhysicalPath
public import GeneralMultibrot.ActualALActualHybridEndMap
public import GeneralMultibrot.ActualALHybridCompleteMarks
public import GeneralMultibrot.ActualCanonicalExteriorPair

@[expose] public section
open Set Filter Topology Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRArbitraryPrefixGeometry GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualALPhysicalMarkedEndSystem GeneralMultibrot.ActualALEmbeddedEndFamily
open GeneralMultibrot.ActualALCompressedPhysicalPath GeneralMultibrot.ActualALActualHybridEndMap
open GeneralMultibrot.ActualALHybridCompleteMarks GeneralMultibrot.ActualALTopologicalEndTransport
open GeneralMultibrot.CanonicalActualSewnPhysicalAccessMarks GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualCanonicalExteriorPair
open GeneralMultibrot.UnboundedEquipotentialRiemann GeneralMultibrot.LittleCycleDynamics
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 3200000
variable {d base:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
  {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
  {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N:ℕ}(A:PhysicalLagContext G V A₀ N)
  {k p:ℕ}(L:LagEmbeddedDisk A k)(K Mk Mk':Fin p→Set ℂ)
  (B:MarkedSystem (A.time.A k).D (fun l=>(A.time.A k).H '' K l))

structure LagMarkedTransport where
  phys:MarkedSystem (lagPhysicalDisk A k) K
  model:MarkedSystem (lagModelDisk A k) (fun l=>A.support.J '' K l)
  emb:OpenPartialHomeomorph ℂ ℂ
  source:emb.source=lagPhysicalDisk A k
  target:emb.target=L.O A
  diff:DifferentiableOn ℂ emb (lagPhysicalDisk A k)
  inv:∀z∈L.O A,emb ((A.time.A k).Q z)=z
  rel:∀z∈lagPhysicalDisk A k,(A.time.A k).Q (emb z)=z
  compactMarks:∀T⊆G.K k,∀z∈lagPhysicalDisk A k,emb z∈(A.time.A k).H '' T↔z∈T
  P:∀l,EndTransport (phys.P (some l)) (B.P (some l)) emb (phys.h (some l)) (B.h (some l))
  Pi:∀l,InjOn (P l).T (S (phys.h (some l)))
  Pmarks:∀l x,x∈actualRealRayMarks hd c (Mk l) (phys.refl l)↔
      (P l).k x∈actualSewnRealRayMarks hd c (Mk l) (A.time.A k).H (B.refl l)
  Q:∀l,TopologicalEndTransport (phys.P (some l)) (model.P (some l)) A.support.J (phys.h (some l)) (model.h (some l))
  Qi:∀l,InjOn (Q l).T (S (phys.h (some l)))
  Qmarks:∀l x,(Q l).b x∈actualRealRayMarks hd A.support.a (Mk' l) (model.refl l)↔
    x∈actualRealRayMarks hd c (Mk l) (phys.refl l)

theorem actual_AL_lag_marked_transport (hc:c∈RepellingInfinite d)(hp:2≤p)
    (hK:∀l,K l⊆G.K k)(hC:∀l,IsCompact (K l))(hConn:∀l,IsPreconnected (K l))
    (hFull:∀l,IsPreconnected (K l)ᶜ)(hNt:∀l,(K l).Nontrivial)
    (hDis:∀l r,l≠r→Disjoint (K l) (K r))
    (hMk:∀l,Mk l⊆K l)(hMk':∀l,Mk' l⊆A.support.J '' K l)
    (hMatch:∀l,TrueGlobalMarkMatch hd c A.support.a A.support.J (Mk l) (Mk' l)):
    Nonempty (LagMarkedTransport A L K Mk Mk' B):=by
  classical
  let C:=A.time.A k
  let W:=lagPhysicalDisk A k
  let W':=lagModelDisk A k
  let J:=A.support.J
  let D:=fun l=>J '' K l
  obtain ⟨hWo,hWs,hWb,hKW,hYW⟩:=actual_lag_physical_disk_geometry A k
  have hW'Pos:0<lagModelHeight A/(d:ℝ)^k:=div_pos (lagModelHeight_pos A) (pow_pos (by positivity) _)
  obtain ⟨hW'o,hW's,hW'b⟩:=actual_green_sublevel_properties hd A.support.ha.1 hW'Pos
  let F:PhysicalHoles W K:=⟨hp,hWo,hC,fun l=>(hK l).trans hKW,hDis⟩
  have hDc(l:Fin p):IsCompact (D l):=(hC l).image J.continuous
  have hDconn(l:Fin p):IsPreconnected (D l):=(hConn l).image _ J.continuous.continuousOn
  have hDf(l:Fin p):IsPreconnected (D l)ᶜ:=by
    change IsPreconnected (J '' K l)ᶜ
    rw [←J.image_compl]
    exact (hFull l).image _ J.continuous.continuousOn
  have hDn(l:Fin p):(D l).Nontrivial:=(hNt l).image J.injective
  have hDd(l r:Fin p)(he:l≠r):Disjoint (D l) (D r):=Set.disjoint_image_of_injective J.injective (hDis l r he)
  have hDsub(l:Fin p):D l⊆W':=by rintro _ ⟨z,hz,rfl⟩;exact hKW (hK l hz)
  let F':PhysicalHoles W' D:=⟨hp,hW'o,hDc,hDsub,hDd⟩
  obtain ⟨S₀⟩:=actual_AL_physical_marked_end_system F hWb hWs hConn hFull hNt
  obtain ⟨S₁⟩:=actual_AL_physical_marked_end_system F' hW'b hW's hDconn hDf hDn
  obtain ⟨j',hjs,hjt,hjd,hji,hjr,hjmarks⟩:=actual_embedded_physical_inverse C L.openO (L.subO A) L.cap L.bij
  have hn:0<towerPeriod base T.q (j+1):=G.per.1
  have hGlob:littleFill A.support.P.L⊆filledJuliaSet d c:=fun v hv=>littleCycle_subset_filled hn A.support.P.L
    (mem_littleCycle.2 ⟨0,hn,v,hv,by simp⟩)
  have hKF(l:Fin p):K l⊆filledJuliaSet d c:=(hK l).trans ((A.capSub k).trans hGlob)
  have hDF(l:Fin p):D l⊆filledJuliaSet d A.support.a:=by
    rw [←A.support.image]
    exact image_mono ((hK l).trans (A.capSub k))
  obtain ⟨hKC,hKconn,hKf,hKnt⟩:=G.K_geometry k
  obtain ⟨P,hPi,hPm⟩:=actual_embedded_physical_end_family hd hc.1 C L.E L.inc hWs hWb hKC hKconn hKf hKnt
    hKW K Mk F hK hConn hFull hNt hKF hMk S₀ B hji
  let X:=physicalDomain W K
  let Y:=physicalDomain W' D
  have hXY:MapsTo J X Y:=by
    intro z hz
    refine ⟨hz.1,?_⟩
    rintro h
    obtain ⟨l,w,hw,he⟩:=mem_iUnion.mp h
    exact hz.2 (mem_iUnion.mpr ⟨l,J.injective he ▸ hw⟩)
  have hYX:MapsTo J.symm Y X:=by
    intro z hz
    refine ⟨by change J (J.symm z)∈W';rw [J.apply_symm_apply];exact hz.1,?_⟩
    intro h
    obtain ⟨l,hl⟩:=mem_iUnion.mp h
    exact hz.2 (mem_iUnion.mpr ⟨l,⟨J.symm z,hl,J.apply_symm_apply _⟩⟩)
  have hXout(l:Fin p):X⊆(K l)ᶜ:=fun z hz he=>hz.2 (mem_iUnion.mpr ⟨l,he⟩)
  have hYout(l:Fin p):Y⊆(D l)ᶜ:=fun z hz he=>hz.2 (mem_iUnion.mpr ⟨l,he⟩)
  have hT(l:Fin p):∃Q:TopologicalEndTransport (S₀.P (some l)) (S₁.P (some l)) J (S₀.h (some l)) (S₁.h (some l)),
      InjOn Q.T (S (S₀.h (some l)))∧∀x,Q.b x∈actualRealRayMarks hd A.support.a (Mk' l) (S₁.refl l)↔
        x∈actualRealRayMarks hd c (Mk l) (S₀.refl l):=by
    obtain ⟨O,Q,hQ⟩:=actual_hybrid_marked_end_map (S₀.ext l) (S₁.ext l) (hC l) (hDc l)
      A.support.qc rfl A.support.slopeNe A.support.slopeLim (S₀.Uend l) (S₁.Uend l) (S₀.refl l) (S₁.refl l)
      F'.openDomain (hXout l) (hYout l) hXY
    have hQi:=actual_homeomorphic_end_lift_inj (S₀.S.af (some l)) (S₁.S.af (some l)) F.openDomain hYX Q
    let E':=actual_global_exterior_pair hd A.support.ha.1
    refine ⟨Q,hQi,?_⟩
    intro x
    exact actual_hybrid_complete_real_mark_iff hd hc.1 A.support.ha.1 (S₀.ext l) (S₁.ext l)
      (hC l) (hDc l) (hKF l) (hDF l) (hMk l) (hMk' l) E' (isCompact_filledJuliaSet hd A.support.a)
      rfl A.support.image hGlob O (S₀.refl l) (S₁.refl l) Q hQ (hMatch l) x
  choose Q hQi hQm using hT
  exact ⟨⟨S₀,S₁,j',hjs,hjt,hjd,hji,hjr,hjmarks,P,hPi,hPm,Q,hQi,hQm⟩⟩

end GeneralMultibrot.ActualALMeasuredSelection
