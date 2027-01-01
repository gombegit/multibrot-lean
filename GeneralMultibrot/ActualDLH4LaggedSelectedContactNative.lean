/-
Exact H4 completed earlier contact for a literal lagged good leaf.
The first essential middle in the genuine source canonical end
forces its actual inflated compact contact. The complete
second-sewn earlier prefix ends at the cap image of that same
physical point; it supplies its exact old ordinary mark. A small
actual physical middle access is built in the earlier cap, then
the true common-ring square and aligned selected middle pin its
new ordinary mark and full compact contact witness.
Source recovery, kernel revalidation pending.
-/
module
public import GeneralMultibrot.ActualDLH4LaggedSelectedContact
public import GeneralMultibrot.ActualDLH4DoubleSewnPrefixMark
public import GeneralMultibrot.ActualDLH4ProjectedSpiralPrefix
public import GeneralMultibrot.ActualDLH4ProjectedPrefixCommonPin
public import GeneralMultibrot.ActualDLH4ProjectedSelectedCompleteContact
public import GeneralMultibrot.ActualDLH4LiteralGapStart
public import GeneralMultibrot.ActualDLH4EmbeddedTerminalAccess
public import GeneralMultibrot.ActualDLLaggedPhysicalRecord
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S bx_pt)
open GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.FoliatedRectangleFlow (Bx)
open GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.ActualDLMaximalInitialLift
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualNestedFilledEndInclusion
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualDLDoubleSewnEmbedding
open GeneralMultibrot.ActualDLDoubleSewnPriorRegistry GeneralMultibrot.ActualDLDoubleSewnPrefixSeed
open GeneralMultibrot.ActualDLLaggedPhysicalRecord GeneralMultibrot.CanonicalActualALCoverPinning
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ActualDLExactMiddleCore
namespace GeneralMultibrot.ActualDLDoubleSewnPriorRegistry
set_option autoImplicit false
set_option maxHeartbeats 4300000
local notation "Ipar"=>Ioo (0:ℝ) 1

theorem actual_lagged_selected_complete_contact_native
    {p:ℕ}{V L B:Set ℂ}{K:Fin p→Set ℂ}{i:Fin p}(hB:B⊆K i∩L)
    {Y' K' B₀:Set ℂ}
    (R:FilledEnd (V\⋃j,K j) (K i))(T:FilledEnd Y' K')(I₀:NestedInclusion R T)
    (C:FilledEnd (R.D\R.H ''(K i∩L)) (R.H ''B))
    (A₀:FilledEnd (V\L) B)(E:DoubleEmbedding i R C A₀)
    {ι κ:Type*}{YS YT:Set ℂ}{N:ι→Filter ℂ}{N':κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    (HS:Sys YS N P h)(HT:Sys YT N' Q k)(a:Arc P h)(b:Arc Q k){f:ℂ→ℂ}
    (C₁:MarkedCoverIso (P a.e) (Q b.e) f (h a.e) (k b.e))
    (M:MarkedFlower HT b){q:ℂ→ℂ}
    (A:PrefixSeed (r:=M.R.W-2) (q:=q) (B₀:=B₀) R T I₀ C)
    (qi:InjOn q (Bx (M.R.W-2)))(hBase:∀w∈Bx (M.R.W-2),q w=Q b.e (M.R.Φ (w+1)))
    {JIdx:Type*}(G:JIdx→SelectedLaggedPrefix R T I₀ C A)(J:∀j,LiteralSecondPrefix (G j))
    (j:JIdx)(hPB:(G j).p∈B)(hFull:Full G J j)
    (Mid:LiteralLaggedMiddle (N:=N) (YS:=YS) (v:=(G j).v) C₁ M (G j).s)
    {Bbase Ephys Vp Vp':Set ℂ}(hBaseB:Bbase⊆B)(hBaseK':Bbase⊆K')
    (hY'Dis:Disjoint Y' K')(hYT:YT⊆T.D\T.H ''Bbase)
    (hEB:Ephys⊆B)(hBaseE:Bbase⊆Ephys)(hBc:IsCompact Bbase)(hEc:IsCompact Ephys)
    (hStart:(G j).p∈Bbase)
    (hYS:YS⊆R.D\R.H ''Ephys)(hN:N a.e=𝓝ˢ (R.H ''Ephys))
    (Aold:RingCoordinates A₀.D (A₀.H ''Bbase))(Rold:ReflectedOrdinaryEnd Aold.theta Aold.P Aold.h)
    (Anew:RingCoordinates A₀.D (A₀.H ''Ephys))(Rnew:ReflectedOrdinaryEnd Anew.theta Anew.P Anew.h)
    (Ao:RingCoordinates Vp Bbase)(Do:RingCoordinates Vp' Ephys)
    (Es:EndTransport Aold.P Ao.P A₀.Q Aold.h Ao.h)
    (Eg:EndTransport (Q b.e) Ao.P T.Q (k b.e) Ao.h)
    (Et:EndTransport Anew.P Do.P A₀.Q Anew.h Do.h)
    (Ep:EndTransport (P a.e) Do.P R.Q (h a.e) Do.h)
    {Jn Jg ℒ:ℂ→ℂ}(Jnd:DifferentiableOn ℂ Jn (S Anew.h))(Jnm:MapsTo Jn (S Anew.h) (S Aold.h))
    (Jne:∀z∈S Anew.h,Aold.P (Jn z)=Anew.P z)(Jnp:∀z∈S Anew.h,Jn (z+1)=Jn z+1)
    (hSq₀:∀z∈S (h a.e),Eg.T (Jg z)=ℒ (Ep.T z))
    (hSq₁:∀z∈S Anew.h,Es.T (Jn z)=ℒ (Et.T z))
    (hMidPin:∀r∈Ipar,Eg.T (Jg ((actualProperPath Mid.β).extend r))=
      Eg.T (M.R.Φ (linePt (G j).x ((G j).s+r*(Mid.t-(G j).s))+1)))
    (hRegions:∀z∈(A₀.H ''Ephys)\(A₀.H ''Bbase),
      ∃D:PhysicalAttachment (A₀.H ''Ephys) (A₀.H ''Bbase) (A₀.D\A₀.H ''Bbase),z∈D.B):
    ∃Z:SpiralCompletedPrefix (T:=A₀.H ''Ephys) Aold Rold
      (smoothCurve (E.G∘(J j).L.g) (E.Gd.continuousOn.comp (J j).L.gd.continuousOn (J j).L.gm)),
      ∃y∈Ephys,y∉Bbase∧(G j).v (G j).s=R.H y∧Aold.P (Z.g 1)=A₀.H y∧Z.g 1∈S Aold.h∧
      ∃u η:ℝ,∃g₁ ξ₁:ℝ→ℂ,
        M.lower u=(G j).x+1∧Es.k Z.x=Eg.k u∧Et.k η=Ep.k (Mid.β.path 0).re∧
        ContinuousOn g₁ (Icc 0 1)∧g₁ 0=Z.g 1∧g₁ 0∈S Aold.h∧
        (∀t∈Ipar,ξ₁ t∈S Anew.h∧g₁ t=Jn (ξ₁ t))∧
        ContactWitness Aold.h Anew.h Jn Z.y (g₁ 0)∧Tendsto ξ₁ (𝓝[>] (0:ℝ)) (𝓝 (η:ℂ)):=by
  let x:ℝ:=(G j).x
  let s:ℝ:=(G j).s
  let t:ℝ:=Mid.t
  let v:ℝ→ℂ:=(G j).v
  have hx:x∈Ioo 0 (M.R.W-2):=(G j).hx
  have hs:s∈Ipar:=(G j).hs
  have hVd:DifferentiableOn ℝ v Ipar:=(G j).vd
  have hVm:MapsTo v Ipar R.D:=(G j).vm.mono_left Ioo_subset_Icc_self
  have hAf:AF YS (𝓝ˢ (R.H ''Ephys)) (P a.e) (h a.e):=hN ▸ HS.af a.e
  have hContact:v s∈R.H ''Ephys:=actual_H4_literal_gap_start_in_inflated
    (hEc.image R.H.continuous) hAf Mid.β (hVd.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hs)) Mid.middle
  obtain ⟨y,hy,hY⟩:=hContact
  have hBcap:Bbase⊆K i:=hBaseB.trans (hB.trans inter_subset_left)
  have hEcap:Ephys⊆K i:=hEB.trans (hB.trans inter_subset_left)
  have hRDis:Disjoint (V\⋃j,K j) (K i):=disjoint_left.mpr fun z hz hzK=>hz.2 (mem_iUnion.mpr ⟨i,hzK⟩)
  have hRect:∀r∈Ipar,linePt x r+1∈Bx M.R.W:=fun r hr=>
    centralDomain_sub _ (central_shift_maps _ (CanonicalQuadCore.bx_pt hx hr))
  have hLeaf:∀r∈Ipar,targetLeaf q x r∈YT:=by
    intro r hr
    change q (linePt x r)∈YT
    rw [hBase (linePt x r) (CanonicalQuadCore.bx_pt hx hr)]
    exact (HT.af b.e).maps (M.R.q.m (hRect _ hr))
  have hYoff:y∉Bbase:=by
    intro hyB
    have hV0:v s∈R.D:=hVm hs
    have hQ:R.Q (v s)=y:=by rw [←hY];exact R.QH (R.KV (hEcap hy))
    have hPhys:T.Q (targetLeaf q x s)=y:=by rw [←(G j).physical _ hs,I₀.rel _ hV0,hQ]
    have hd:=hYT (hLeaf s hs)
    exact hd.2 (actual_H4_filled_subcompact_preimage T hY'Dis hBaseK' ▸
      (show targetLeaf q x s∈T.D∩T.Q ⁻¹'Bbase from ⟨hd.1,by change T.Q (targetLeaf q x s)∈Bbase;rw[hPhys];exact hyB⟩))
  obtain ⟨W,hW0,hW1,u,z,hu,hz,g,gc,gd,gm,hg,g0,z₁,hz₁⟩:=
    actual_projected_complete_prefix_calibration hB R T I₀ C A₀ E M A qi hBase G J j hPB hFull
      hBaseB hBaseK' hY'Dis hYT hEB hBaseE hBc hStart hy hY.symm Aold Rold Ao Es Eg hRegions
  have hW0E:W.g 0∈A₀.H ''Ephys:=hW0.symm ▸ mem_image_of_mem _ (hBaseE hStart)
  have hW1E:W.g 1∈A₀.H ''Ephys:=hW1.symm ▸ mem_image_of_mem _ hy
  have hW1off:W.g 1∉A₀.H ''Bbase:=by
    rintro ⟨w,hw,hwe⟩
    have he:w=y:=A₀.H.injective (hwe.trans hW1)
    exact hYoff (he ▸ hw)
  obtain ⟨Z,hZg,hZW,hZx,hZy⟩:=actual_H4_spiral_complete_prefix Aold Rold W hW0E hW1E gc gd gm hg g0 hz₁
  let Γ₀:Path (W.g 0) (W.g 1):=⟨⟨fun t=>W.g t,W.continuous.comp continuous_subtype_val⟩,rfl,rfl⟩
  have hΓ₀:EqOn Γ₀.extend W.g Ipar:=by
    intro r hr
    rw [Path.extend_apply _ ⟨hr.1.le,hr.2.le⟩]
    rfl
  have hW1D:W.g 1∈A₀.D:=hW1.symm ▸ A₀.HV (mem_image_of_mem _ (A₀.KV (hEB hy)))
  obtain ⟨hg1,hP1⟩:=actual_H4_completed_prefix_interior_endpoint A₀.Dopen (hBc.image A₀.H.continuous)
    Aold Γ₀ ⟨hW1D,hW1off⟩ gc gm (fun r hr=>(hg r hr).trans (hΓ₀ hr).symm)
  let ζ:ℝ→ℂ:=fun r=>M.R.Φ (linePt x (s*r)+1)
  let χ:ℝ→ℂ:=fun r=>Eg.T (M.R.Φ (linePt x r+1))
  have hχm:MapsTo (fun r:ℝ=>M.R.Φ (linePt x r+1)) Ipar (S (k b.e)):=fun r hr=>M.R.q.m (hRect _ hr)
  have hχc:ContinuousOn χ Ipar:=Eg.d.continuousOn.comp
    (M.R.q.d.continuousOn.comp (by unfold linePt; fun_prop) hRect) hχm
  have hζRect:∀r∈Ioc (0:ℝ) 1,linePt x (s*r)+1∈Bx M.R.W:=fun r hr=>hRect _
    ⟨mul_pos hs.1 hr.1,(mul_le_mul_of_nonneg_left hr.2 hs.1.le).trans_lt (by simpa using hs.2)⟩
  have hζc:ContinuousOn ζ (Ioc (0:ℝ) 1):=M.R.q.d.continuousOn.comp (by unfold linePt; fun_prop) hζRect
  have hζm:MapsTo ζ (Ioc (0:ℝ) 1) (S (k b.e)):=fun r hr=>M.R.q.m (hζRect r hr)
  obtain ⟨u',hu',hLo⟩:=actual_marked_lower_at_rect_position M (show x+1∈Ioo 0 M.R.W from ⟨by linarith [hx.1],by linarith [hx.2]⟩)
  have he:u'=u:=M.lowerMono.injective (hu'.trans hu.symm)
  subst u'
  have hζ0:Tendsto ζ (𝓝[>] (0:ℝ)) (𝓝[S (k b.e)] (u:ℂ)):=by
    apply (hLo.comp (actual_positive_scale_lower_nhds hs.1)).congr
    intro r
    dsimp [ζ]
    congr 1
    simp [linePt]
    ring
  -- Both completed prefixes represent the same exact earlier
  -- curve. Recover its literal projection, not only its endpoints.
  have hWpt:∀r∈Ipar,W.g r=E.G ((J j).L.g r):=by
    intro r hr
    have he:=congrArg (fun γ:Curve Ipar ℂ=>γ.path ⟨r,hr⟩) W.curve
    exact he.symm
  have hProj:∀r∈Ipar,A₀.Q (Aold.P (g r))=T.Q (Q b.e (ζ r)):=by
    intro r hr
    rw [hg _ hr,hWpt r hr,E.proj _ ((J j).L.gm hr),←I₀.rel _ (A.maps ((J j).L.gm hr))]
    have hq:linePt x (s*r)∈Bx (M.R.W-2):=CanonicalQuadCore.bx_pt hx
      ⟨mul_pos hs.1 hr.1,(mul_lt_mul_of_pos_left hr.2 hs.1).trans_le (by simpa using hs.2.le)⟩
    have hL:=(J j).L.physical r hr
    rw [hFull.1] at hL
    exact congrArg T.Q (hL.trans (hBase _ hq))
  have hOld:Es.T (g 1)=χ s:=by
    simpa only [ζ,χ,mul_one] using
      (actual_H4_projected_prefix_pin_common_lift Aold Ao (HT.af b.e) Es Eg gc hζc gm hζm g0 hζ0 hz hProj hg1).1
  -- Small actual middle access in the earlier A₀ cap.
  let w:ℝ→ℂ:=R.Q∘v
  have wc:ContinuousOn w Ipar:=R.Qdiff.continuousOn.comp hVd.continuousOn hVm
  have hw0:w s=y:=by change R.Q (v s)=y;rw [←hY];exact R.QH (R.KV (hEcap hy))
  have hwOff:∀r∈Ipar,w (s+r*(t-s))∉Ephys:=by
    intro r hr hbad
    have hβ: (actualProperPath Mid.β).extend r∈S (h a.e):=by
      rw [Path.extend_apply _ ⟨hr.1.le,hr.2.le⟩]
      exact Mid.β.interior _ hr
    have hM:P a.e ((actualProperPath Mid.β).extend r)=v (s+r*(t-s)):=by
      rw [Path.extend_apply _ ⟨hr.1.le,hr.2.le⟩]
      exact Mid.middle _ hr
    have hh:=hYS ((HS.af a.e).maps hβ)
    rw [hM] at hh
    exact hh.2 (actual_H4_filled_subcompact_preimage R hRDis hEcap ▸
      (show v (s+r*(t-s))∈R.D∩R.Q ⁻¹'Ephys from ⟨hh.1,hbad⟩))
  have hMid:∀r∈Ipar,(R.Q∘P a.e) ((actualProperPath Mid.β).extend r)=w (s+r*(t-s)):=by
    intro r hr
    change R.Q (P a.e ((actualProperPath Mid.β).extend r))=_
    rw [Path.extend_apply _ ⟨hr.1.le,hr.2.le⟩]
    exact congrArg R.Q (Mid.middle ⟨r,hr.1.le,hr.2.le⟩ hr)
  obtain ⟨r₀,hr₀,p₀,Γ,hΓ,hΓP,hrm,hrL⟩:=actual_H4_embedded_terminal_access A₀ hEB wc hs Mid.st Mid.endLe
    (hw0.symm ▸ hy) hwOff hMid
  have hStartΓ:Z.Γ 1=A₀.H (w s):=by rw [hZW,hW1,hw0]
  let Γ':Path (Z.Γ 1) p₀:=
    {toFun:=Γ,continuous_toFun:=Γ.continuous,source':=Γ.source.trans hStartΓ.symm,target':=Γ.target}
  have hZ1:Z.g 1∈S Aold.h:=hZg.symm ▸ hg1
  have hZold:Es.T (Z.g 1)=χ s:=by rw [hZg];exact hOld
  have hZP:Aold.P (Z.g 1)=Z.Γ 1:=by rw [hZg,hZW];exact hP1
  obtain ⟨g₁,ξ₁,η,hη,hgc,hg0,hPair,hC,hLim⟩:=
    actual_H4_projected_selected_complete_contact HS HT a b Aold Anew Rold Rnew Ao Do Es Et Eg Ep
      Jnd Jnm Jne Jnp hSq₀ hSq₁ A₀.Dopen (hBc.image A₀.H.continuous) (hEc.image A₀.H.continuous)
      Mid.β hs Mid.st Mid.endLe hχc hMidPin Z hZ1 hZold hZP Γ' hΓ (by fun_prop) hrm hrL hΓP
  have hYend:Aold.P (Z.g 1)=A₀.H y:=by rw [hZP,hZW,hW1]
  exact ⟨Z,y,hy,hYoff,hY.symm,hYend,hZ1,u,η,g₁,ξ₁,hu,by rw[hZx];exact hz,hη,hgc,hg0,hg0.symm ▸ hZ1,hPair,hC,hLim⟩

end GeneralMultibrot.ActualDLDoubleSewnPriorRegistry
