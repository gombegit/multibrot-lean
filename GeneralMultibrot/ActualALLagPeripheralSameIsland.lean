/- An actual lower-lower target reference, even an intrinsically
wide nonhop peripheral class, lifts to a lower-lower reference
on the SAME named physical fine compact island.

Pin the selected original source path in a true sufficiently
low source collar using the exact EndExhaustion. Its actual
marked return sends that lift into the low target collar, where
there is one exact integer shift to the literal target path.
The resulting inverse lift agrees with the whole original source
path by the true regular covering uniqueness, not a global
injectivity assumption. Both actual ideal endpoint real labels
and the possible winding are retained. Source pending check. -/
module
public import GeneralMultibrot.ActualALLagSelectedEndpointPhases
public import GeneralMultibrot.CanonicalActualIntrinsicEndIndices
public import GeneralMultibrot.CanonicalActualALCoverPinning

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalActualALCoverPinning GeneralMultibrot.CanonicalActualIntrinsicEndIndices
open GeneralMultibrot.CanonicalActualALClassType GeneralMultibrot.CanonicalActualALRealizationStep
open GeneralMultibrot.PrimitiveProperHomotopyTails
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 3500000

variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
    {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}(A:PhysicalLagContext G V A₀ N)
    {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A i T')
    (t:ℕ)(D:RelativeFineTimeData A M t)

local notation "B"=>A.time.A t
local notation "B₀"=>A.time.A 0
local notation "p"=>towerPeriod 1 T'.relative (i+1)
local notation "K"=>actualSewnFineHole A M t D
local notation "X"=>actualSewnFineDomain A M t D
local notation "C"=>relativeCoarsePhysical A M
local notation "P"=>D.S.P
local notation "h"=>D.S.h
local notation "P₀"=>M.marked.B.S.P
local notation "h₀"=>M.marked.B.S.h

theorem actual_AL_lag_peripheral_same_island
    (γ:C(I,ℂ))(hγ:∀r,γ r∈(A.time.A t).D)(hI:∀r∈Ioo (0:I) 1,γ r∈X)
    {i₀ i₁:Fin D.P.m}(hi₀:γ 0∈K i₀)(hi₁:γ 1∈K i₁)
    (k:Fin p){J₀ J₁:Set ℝ}(β:ProperIdealPath (h₀ (some k)) 0 0 J₀ J₁)
    (hβ:∀r∈Ioo (0:I) 1,P₀ (some k) (β.path r)=D.R.G (γ r)):
    D.P.index i₀=k∧i₁=i₀∧
    ∃n:ℤ,∃α:ProperIdealPath (h (some i₀)) 0 0 univ univ,
      (∀r∈Ioo (0:I) 1,P (some i₀) (α.path r)=γ r)∧
      (∀r∈Ioo (0:I) 1,D.R.G (P (some i₀) (α.path r))=P₀ (some k) (β.path r))∧
      ∃he:D.P.index i₀=k,
      (D.L i₀).a ((β.path 0).re+n)=(α.path 0).re∧
      (D.L i₀).a ((β.path 1).re+n)=(α.path 1).re∧
      (∀r∈Ioo (0:I) 1,(D.L i₀).T (α.path r)=β.path r+n)∧
      ((α.path 0).re<(α.path 1).re↔(β.path 0).re<(β.path 1).re):=by
  classical
  let δ:=actualReturnPath B B₀ D.R γ hγ
  have hComp:IsCompact ((A.time.A 0).H '' C k):=(M.marked.coarse.compact k).image (A.time.A 0).H.continuous
  have h0:δ 0∈(A.time.A 0).H '' C k:=
    actual_literal_gap_start_mem hComp (M.marked.B.S.S.af (some k)) β δ hβ
  have he:D.P.index i₀=k:=actual_AL_selected_fine_endpoint_phase A M t D i₀ k hi₀ h0
  subst k
  let L:=D.L i₀
  let A₁:=D.S.S.af (some i₀)
  let A₂:=M.marked.B.S.S.af (some (D.P.index i₀))
  obtain ⟨ε,hε,hInj⟩:=A₂.inj
  obtain ⟨η,hη,hLow⟩:=L.low ε hε
  let s:=min η (h (some i₀))/2
  have hs₀:0<min η (h (some i₀)):=lt_min hη A₁.h_pos
  have hs:0<s:=half_pos hs₀
  have hsη:s<η:=(half_lt_self hs₀).trans_le (min_le_left _ _)
  have hsh:s<h (some i₀):=(half_lt_self hs₀).trans_le (min_le_right _ _)
  obtain ⟨O,hOo,hKO,hO⟩:=D.S.exhaust.inner i₀ s hs
  have hN₀:γ⁻¹'O∈𝓝 (0:I):=γ.continuous.continuousAt (hOo.mem_nhds (hKO hi₀))
  have hN₁:{r:I|(β.path r).im<ε}∈𝓝 (0:I):=
    ((isOpen_lt (continuous_im.comp β.path.continuous) continuous_const).mem_nhds
      (by change (β.path 0).im<ε; rw [β.start.2];exact hε))
  have hCl:(0:I)∈closure (Ioo (0:I) 1):=by
    rw [closure_Ioo (by norm_num:(0:I)≠1)];simp
  obtain ⟨r,hr,hrI⟩:=mem_closure_iff_nhds.mp hCl _ (inter_mem hN₀ hN₁)
  obtain ⟨z,hzs,hz⟩:=hO ⟨hr.1,hI r hrI⟩
  have hzS:z∈S (h (some i₀)):=⟨hzs.1,hzs.2.trans hsh⟩
  have hProj:P₀ (some (D.P.index i₀)) (β.path r)=P₀ (some (D.P.index i₀)) (L.T z):=by
    rw [hβ r hrI,L.phys _ hzS,hz]
  obtain ⟨n,hn⟩:=hInj _ (β.interior r hrI) _ (L.Tm hzS) hr.2 (hLow z hzS (hzs.2.trans hsη)) hProj
  have hShift(y:ℝ):Tendsto (fun z:ℂ=>z+n)
      (𝓝[S (h₀ (some (D.P.index i₀)))] (y:ℂ))
      (𝓝[S (h₀ (some (D.P.index i₀)))] ((y+n:ℝ):ℂ)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · push_cast
      exact ((continuous_id.add continuous_const).tendsto _).mono_left nhdsWithin_le_nhds
    · exact eventually_mem_nhdsWithin.mono (fun w hw=>CanonicalIdeal.add_mem hw n)
  let b:ℝ→ℂ:=(actualProperPath β).extend
  have bM:MapsTo b (Ioo (0:ℝ) 1) (S (h₀ (some (D.P.index i₀)))):=by
    intro u hu
    change (actualProperPath β).extend u∈_
    rw [Path.extend_apply _ ⟨hu.1.le,hu.2.le⟩]
    exact β.interior _ hu
  let v:ℝ→ℂ:=fun u=>L.R (b u+n)
  have hvM:MapsTo v (Ioo (0:ℝ) 1) (S (h (some i₀))):=fun u hu=>L.Rm (CanonicalIdeal.add_mem (bM hu) n)
  have hBc:Continuous b:=(actualProperPath β).continuous_extend
  have hvC:ContinuousOn v (Ioo 0 1):=L.Rd.continuousOn.comp
    (hBc.add continuous_const).continuousOn (fun u hu=>CanonicalIdeal.add_mem (bM hu) n)
  have hVL:Tendsto v (𝓝[>] (0:ℝ)) (𝓝 (L.a ((β.path 0).re+n):ℂ)):=
    (L.alo _).comp ((hShift _).comp (actual_proper_lower_start_limit β))
  have hVR:Tendsto v (𝓝[<] (1:ℝ)) (𝓝 (L.a ((β.path 1).re+n):ℂ)):=
    (L.alo _).comp ((hShift _).comp (GeneralMultibrot.CanonicalActualHopMarkCount.actual_proper_lower_finish_limit β))
  obtain ⟨α,hα0,hα1,hα⟩:=actual_complete_strip_path (e:=0) (f:=0) hvC hvM hVL hVR (by simp) (by simp)
  have hαEq(u:I)(hu:u∈Ioo (0:I) 1):α.path u=L.R (β.path u+n):=by
    rw [hα u hu]
    change L.R ((actualProperPath β).extend (u:ℝ)+n)=_
    rw [Path.extend_apply _ u.2]
    rfl
  have hLT(u:I)(hu:u∈Ioo (0:I) 1):L.T (α.path u)=β.path u+n:=by
    rw [hαEq u hu,L.TR _ (CanonicalIdeal.add_mem (β.interior u hu) n)]
  have hαProj(u:I)(hu:u∈Ioo (0:I) 1):
      D.R.G (P (some i₀) (α.path u))=P₀ (some (D.P.index i₀)) (β.path u):=by
    rw [←L.phys _ (α.interior u hu),hLT u hu,A₂.per (β.interior u hu) n]
  -- Both continuous original physical proper lifts have exactly
  -- the same full target path in the true regular covering.
  let J:=Ioo (0:I) 1
  let f:J→X:=fun u=>⟨P (some i₀) (α.path u),A₁.maps (α.interior u u.2)⟩
  let g:J→X:=fun u=>⟨γ u,hI u u.2⟩
  haveI:PreconnectedSpace J:=isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  have hf:Continuous f:=((continuousOn_iff_continuous_domRestrict.mp
    (A₁.diff.continuousOn.comp α.path.continuous.continuousOn α.interior))).subtype_mk _
  have hg:Continuous g:=(γ.continuous.comp continuous_subtype_val).subtype_mk _
  have hRel:D.f.restrict∘f=D.f.restrict∘g:=funext fun u=>Subtype.ext
    ((hαProj u u.2).trans (hβ u u.2))
  have hBase:f ⟨r,hrI⟩=g ⟨r,hrI⟩:=by
    apply Subtype.ext
    change P (some i₀) (α.path r)=γ r
    rw [hαEq r hrI,←hn,L.RT _ hzS]
    exact hz
  have hEq:=D.cover.eq_of_comp_eq hf hg hRel ⟨r,hrI⟩ hBase
  have hLiteral(u:I)(hu:u∈Ioo (0:I) 1):P (some i₀) (α.path u)=γ u:=
    congrArg Subtype.val (congrFun hEq ⟨u,hu⟩)
  have h1:γ 1∈K i₀:=actual_literal_peripheral_gap_finish_mem
    ((D.P.compact i₀).image (A.time.A t).H.continuous) A₁ α γ hLiteral
  have hSame:i₁=i₀:=by
    by_contra hn
    exact disjoint_left.1 (Set.disjoint_image_of_injective (A.time.A t).H.injective (D.P.disjoint hn)) hi₁ h1
  refine ⟨rfl,hSame,n,α,hLiteral,hαProj,rfl,?_,?_,hLT,?_⟩
  · simp [hα0,L]
  · simp [hα1,L]
  · rw [hα0,hα1,ofReal_re,ofReal_re,L.am.lt_iff_lt,add_lt_add_iff_right]

end GeneralMultibrot.ActualALMeasuredSelection
