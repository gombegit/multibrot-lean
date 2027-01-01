/- Source-only stronger actual corrected measured-height consumer, retaining literal physical room and target bound. This constructs a
genuine original analytic return sample, not a new virtual
polynomial-like pseudo-map. The only substantive upstream height
premise is on the literal canonical physical diagram of the actual
corrected cycle. The original parameter can be outside M. -/
module
public import GeneralMultibrot.ActualPrimitiveDegreeOnlyCorrection
public import GeneralMultibrot.ActualPrimitiveMeasuredRecoverySample
public import GeneralMultibrot.ActualPrimitiveCorrectedPhaseFrames
public import GeneralMultibrot.ActualPrimitiveRecoverySampleData
public import GeneralMultibrot.ActualPrimitiveRecoveredSampleFromFunnel
public import GeneralMultibrot.RigidityLocalQC
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Pointwise
open GeneralMultibrot NoWanderingDomains
open GeneralMultibrot.CanonicalQuadCore (S S_mono)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualPrimitiveFixedHeightCollar
open GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
open GeneralMultibrot.ActualPrimitiveNearClassActualCycle
open GeneralMultibrot.ActualPrimitiveLinkedPaths
open GeneralMultibrot.ActualPrimitivePseudoCycleMarkData
open GeneralMultibrot.ActualPrimitiveCorrectedPhaseFrames
open GeneralMultibrot.ActualPrimitiveAllPhaseFunnelGeometry
open GeneralMultibrot.ActualPrimitiveFunnelPhysicalRoom
open GeneralMultibrot.ActualPrimitiveRecoveredSampleFromFunnel
open GeneralMultibrot.ActualPrimitiveRecoveryDiskPower
open GeneralMultibrot.RigidityLocalQC
open GeneralMultibrot.ActualPrimitiveMeasuredRecoverySample
open GeneralMultibrot.ActualPrimitiveDegreeOnlyCorrection
open GeneralMultibrot.CanonicalCoreArea (physicalDomain physicalF)
namespace GeneralMultibrot.ActualPrimitiveDegreeOnlyCopyMeasuredRoom
set_option maxHeartbeats 5000000

/-- Select all geometric and frame constants before the corrected
physical sample. A true actual measured central height ν, with the
same physical marked phase diagrams, yields this Sample. -/
theorem actual_degree_only_copy_room_from_corrected_measured_height {d:ℕ}(hd:2≤d)
    {ν:ℝ}(hν:0<ν):
    ∃b e C:ℝ,0<C∧0<b∧b≤1/16∧0<e∧e≤correctionCap d∧
      ∀{p:ℕ}(hp:2≤p){c Z a:ℂ}(hZ:Z≠0)
      {K:Set ℂ}(hK:IsCompact K)(hKc:IsPreconnected K)(hK0:0∈K)(hK1:1∈K)
      (D:AdmissibleSource d p c)(T:ActualCycle d p c D Z K b e),
      let A:=(fun z:ℂ=>Z*z) ''K
      let F:=criticalIter d c∘T.φ
      let O:=ball (0:ℂ) 8
      let Kᵢ:=fun i:Fin p=>F^[i.val] ''A
      let Y:=physicalDomain O Kᵢ
      (∀i:Fin p,Kᵢ i⊆O)→F⁻¹'O⊆O→
      (Z=(criticalIter d c)^[p] 0)→
      (∀W:Set ℂ,IsOpen W→A⊆W→Linked d p c W a)→
      ∀{P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{φ θ:Fin p→ℂ→ℂ},
      (H:Sys Y (physicalF O Kᵢ) P h)→
      ν≤h (some ⟨0,by omega⟩)→
      (∀i:Fin p,ExteriorPair (Kᵢ i) (φ i) (θ i))→
      (∀i:Fin p,UniversalEnd Y (𝓝ˢ (Kᵢ i)) (θ i) (P (some i)) (h (some i)))→
      IsPreconnected (⋃i:Fin p,Kᵢ i)ᶜ→
        ∃b₀ B ρ r:ℝ,0<b₀∧0<B∧0<ρ∧ρ<1∧0<r∧r<1∧
        ∃S:Sample d p c Z a K b₀ B ρ r,
          S.source.V⊆O∧
          (∀z∈A,ball z (b*Metric.diam A)⊆S.source.E)∧
          (∀z∈closure S.source.E,ball z (b*Metric.diam A)⊆S.source.V)∧
          Metric.diam S.source.V≤C*Metric.diam A:=by
  obtain ⟨s,γ,t,ε₀,hs,hγ,hγs,ht,htd,hε₀,hε04,hsmall,hFrames⟩:=actual_corrected_phase_frames hd hν
  let a' := s-γ/2
  have ha':0<a':=by dsimp[a'];linarith
  have ha's:a'<s:=by dsimp[a'];linarith
  obtain ⟨δ,C,hδ,hC,hRoom⟩:=actual_uniform_central_funnel_room hs ha' ha's (show 4*s≤ν by linarith) ht
  let b:=min δ (1/16:ℝ)
  let e:=min ε₀ (correctionCap d)
  have he:0<e:=lt_min hε₀ (actual_correction_cap_pos d)
  have he4:e≤1/4:=(min_le_left _ _).trans hε04
  have hb:0<b:=lt_min hδ (by norm_num)
  refine ⟨b,e,C,hC,hb,min_le_right _ _,he,min_le_right _ _,?_⟩
  intro p hp c Z a hZ K hK hKc hK0 hK1 D T
  let D₀:=Metric.diam K
  have hD₀:0<D₀:=Metric.diam_pos (⟨0,hK0,1,hK1,zero_ne_one⟩) hK.isBounded
  have hDiam:Metric.diam K=D₀:=rfl
  obtain ⟨b₀,B,ρ,r,hb₀,hB,hρ,hρ1,hr,hr1,hSample⟩:=actual_recovered_samples_from_uniform_physical_room hδ hC hD₀
  dsimp only
  intro hKO hPre hZret hLinked P h φ θ H hH E B' hAllFull
  letI:NeZero p:=⟨by omega⟩
  let hp0:0<p:=by omega
  let i₀:Fin p:=⟨0,hp0⟩
  let A:=(fun z:ℂ=>Z*z) ''K
  let F:=criticalIter d c∘T.φ
  let O:=ball (0:ℂ) 8
  let Kᵢ:=fun i:Fin p=>F^[i.val] ''A
  let Y:=physicalDomain O Kᵢ
  have hA0:(0:ℂ)∈A:=⟨0,hK0,by simp⟩
  have hA1:Z∈A:=⟨1,hK1,by simp⟩
  have hAeq:Kᵢ i₀=A:=by simp[Kᵢ,i₀]
  have hDA:Metric.diam A=‖Z‖*D₀:=by change Metric.diam (Z • K)=_;rw[diam_smul₀,hDiam]
  have hDA0:0<Metric.diam A:=by rw[hDA];positivity
  obtain ⟨M⟩:=actual_pseudo_cycle_mark_data hd hp T.fix hA0
    (fun i=>T.phaseCompact i.val) (fun i=>T.phaseConnected i.val)
    (fun i=>T.phaseFull i.val i.isLt) (fun i=>T.phaseNontrivial i.val i.isLt)
    (fun i j hij=>T.phaseDisjoint i.val i.isLt j.val j.isLt (fun h=>hij (Fin.ext h)))
    T.returnEq T.complete
  obtain ⟨β,hβ⟩:=qc_smallPerturbation T.smooth (fun z=>(T.derivative z).trans he4)
  have hφQC:IsQCAnalytic T.φ β:=by
    convert hβ using 1
    funext z
    exact T.eq z
  have hOo:IsOpen O:=isOpen_ball
  have hOb:IsBounded O:=isBounded_ball
  have hOc:IsConnected O:=⟨nonempty_ball.2 (by norm_num),(convex_ball _ _).isPreconnected⟩
  have hOf:IsPreconnected Oᶜ:=bounded_simplyConnected_full hOo ((convex_ball _ _).isSimplyConnected hOc.nonempty) hOb
  have hFrame:∀i:Fin p,Nonempty (PhaseFrame (K:=Kᵢ i) (P:=P (some i₀)) (P':=P (some i))
      (h:=h (some i₀)) (a:=if i.val=0 then s-γ/2 else h (some i)/2) (t:=t) (s:=s)
      (F^[p-i.val]) (θ i) (if i.val=0 then d else 1)):=
    hFrames hp0 D M hφQC T.fix T.compact.isClosed T.source T.smooth T.eq T.off
      he.le (min_le_left _ _) T.derivative hOo hOb hOc hOf hKO hPre hAllFull hH E B'
  let Cᵢ:∀i:Fin p,PhaseFrame (K:=Kᵢ i) (P:=P (some i₀)) (P':=P (some i))
      (h:=h (some i₀)) (a:=if i.val=0 then s-γ/2 else h (some i)/2) (t:=t) (s:=s)
      (F^[p-i.val]) (θ i) (if i.val=0 then d else 1):=fun i=>Classical.choice (hFrame i)
  have hY:∀i:Fin p,Y⊆(Kᵢ i)ᶜ:=fun i z hz hi=>hz.2 (mem_iUnion.2 ⟨i,hi⟩)
  have hCycle:∀i:Fin p,F^[i.val] ''Kᵢ i₀=Kᵢ i:=by intro i;rw[hAeq]
  have hRet:∀i:Fin p,MapsTo (F^[p-i.val]) (Kᵢ i) (Kᵢ i₀):=by
    intro i z hz
    obtain ⟨w,hw,rfl⟩:=hz
    change F^[p-i.val] (F^[i.val] w)∈Kᵢ i₀
    have hRetA : F^[p] '' A = A := T.returnEq
    rw[←iterate_add_apply,Nat.sub_add_cancel i.isLt.le,hAeq,←hRetA]
    exact mem_image_of_mem _ hw
  have hF:Continuous F:=(by unfold criticalIter;fun_prop:Continuous (criticalIter d c)).comp T.φ.continuous
  have hsh:s<h (some i₀)/2:=by linarith
  obtain ⟨U,V,hU,hV,hVeq,hVfr,hKU,hMap,hFr,hLow,hInner,hFib,hImgs,hPhase⟩:=
    actual_all_phase_funnel_geometry hd hp0 hF H E B' M.compact M.connected
      (fun i=>(M.nontriv i).nonempty) hY (fun i j hij=>M.disjoint hij) hCycle hRet hs hsh ha' ha's ht Cᵢ
  have hFib₀:∀z∈S (h (some i₀)),∀w∈S (h (some i₀)),z.im<h (some i₀)/2→w.im<h (some i₀)/2→
      P (some i₀) z=P (some i₀) w→∃n:ℤ,w=z+n:=
    fun z hz w hw hz' hw' he=>actual_sys_half_fibers H (some i₀) ⟨hz.1,hz'⟩ ⟨hw.1,hw'⟩ he
  have hD0':0<Metric.diam (Kᵢ i₀):=by rwa[hAeq]
  obtain ⟨hUV,hRoomU,hRoomV,hVDiam⟩:=hRoom hH (Cᵢ i₀).tsmall (M.compact i₀) (M.connected i₀)
    (M.nontriv i₀).nonempty hD0' (hU i₀).isOpen hV.isOpen hV.isBounded (E i₀)
    (B' i₀) (Cᵢ i₀).chart (Cᵢ i₀).avoids (hY i₀) hFib₀ (hFib i₀) (hInner i₀)
    hLow hVeq hVfr
  have hMap₀:MapsTo (F^[p]) (U i₀) V:=by simpa[i₀] using hMap i₀
  have hFr₀:∀z∈frontier (U i₀),F^[p] z∉V:=by
    intro z hz hFz
    have he:F^[p] z∈frontier V:=by simpa[i₀] using hFr i₀ hz
    exact he.2 (hV.isOpen.interior_eq.symm▸hFz)
  obtain ⟨D',hDU,hDV,hDE,hL,A₀,A₁,ω,hω,hf,hi,hf0,hfLo,hfHi,hg,hgi,hg1,hgLo,hgHi,hNest,hCap,hPower,hImages⟩:=
    hSample hd hp0 hZ hK hKc hK0 hK1 hDiam hb (min_le_left _ _) D T
      (hU i₀) hV (by simpa only [i₀, Fin.val_mk, iterate_zero, image_id] using! hKU i₀) hUV (by simpa only [i₀, Fin.val_mk, iterate_zero, image_id] using! hRoomU) (by simpa only [i₀, Fin.val_mk, iterate_zero, image_id] using! hRoomV)
      (by simpa only [i₀, Fin.val_mk, iterate_zero, image_id] using! hVDiam) hMap₀ hFr₀ hPhase hZret hLinked
  let f:ℂ→ℂ:=fun z=>A₀.φ z/Z
  let g:ℂ→ℂ:=fun z=>A₁.φ z/Z
  have hFp:f ''Disk=(fun z:ℂ=>z/Z) ''D'.E:=by
    change (fun z=> A₀.φ z/Z) ''ball (0:ℂ) 1=_
    rw[show (fun z=>A₀.φ z/Z)=(fun z:ℂ=>z/Z)∘A₀.φ by rfl,Set.image_comp,A₀.φb.image_eq,hDU]
  have hGp:g ''Disk=(fun z:ℂ=>z/Z) ''D'.V:=by
    change (fun z=> A₁.φ z/Z) ''ball (0:ℂ) 1=_
    rw[show (fun z=>A₁.φ z/Z)=(fun z:ℂ=>z/Z)∘A₁.φ by rfl,Set.image_comp,A₁.φb.image_eq,hDV]
  let S₀:Sample d p c Z a K b₀ B ρ r:=⟨D',hDE,hL,by simpa[hDU] using (hU i₀).isCompact_closure,by simpa[hDU,hDV] using hUV,
    by rw[hDV];exact bounded_simplyConnected_full hV.isOpen hV.isSimplyConnected hV.isBounded,
    by simpa[hDV] using hV.isBounded,f,g,ω,hω,hf,hi,hf0,hfLo,hfHi,hg,hgi,hg1,hgLo,hgHi,hFp,hGp,hNest,hCap,hPower⟩
  refine ⟨b₀,B,ρ,r,hb₀,hB,hρ,hρ1,hr,hr1,S₀,?_,?_,?_,?_⟩
  · change D'.V⊆O
    rw[hDV,hVeq]
    refine union_subset (hKO i₀) ?_
    rintro _ ⟨z,hz,rfl⟩
    exact ((H.af (some i₀)).maps (S_mono (hsh.le.trans (half_le_self (H.pos _).le)) hz)).1
  · intro z hz
    change ball z (b*Metric.diam A)⊆D'.E
    rw[hDU]
    simp only [i₀, Fin.val_mk, iterate_zero, image_id] at hRoomU
    exact (ball_subset_ball (mul_le_mul_of_nonneg_right (min_le_left _ _) hDA0.le)).trans
      (hRoomU z hz)
  · intro z hz
    change ball z (b*Metric.diam A)⊆D'.V
    rw[hDV]
    change z ∈ closure D'.E at hz
    simp only [i₀, Fin.val_mk, iterate_zero, image_id] at hRoomV
    exact (ball_subset_ball (mul_le_mul_of_nonneg_right (min_le_left _ _) hDA0.le)).trans
      (hRoomV z (by rwa[hDU] at hz))
  · change Metric.diam D'.V≤C*Metric.diam A
    rw[hDV,←hAeq]
    exact hVDiam

end GeneralMultibrot.ActualPrimitiveDegreeOnlyCopyMeasuredRoom
