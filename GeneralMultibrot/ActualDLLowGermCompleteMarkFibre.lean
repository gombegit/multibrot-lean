/- A genuine same-petal low ordinary return sends d actual distinct
marked directions to one actual fixed mark. This determines the
complete periodic boundary fibre in the ALREADY CHOSEN global
ring, including every real deck translate. -/
module
public import GeneralMultibrot.ActualDLGlobalOrdinaryReturn
public import GeneralMultibrot.ActualDLTranslatedSideCalibration
public import GeneralMultibrot.ActualDLMarkComplete
public import GeneralMultibrot.ActualShortestPortraitSector
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualDLMarkComplete GeneralMultibrot.ActualShortestPortraitSector
namespace GeneralMultibrot.ActualDLLowGermCompleteMarkFibre
set_option maxHeartbeats 1700000

/-- Mark fibre exhaustion follows by true degree-d monotone real
return, once the d distinct directions are known to map to the
same returned marked direction. All lifts in the global deck are
included. -/
theorem actual_low_germ_complete_mark_fibre {d:ℕ}(hd:0<d)
    {U K:Set ℂ}(A:RingCoordinates U K)(RA:ReflectedOrdinaryEnd A.theta A.P A.h)
    {F L:ℂ→ℂ}{μ:ℝ→ℝ}(μm:StrictMono μ)(μp:∀x,μ (x+1)=μ x+(d:ℝ))
    (hL:∀x:ℝ,Tendsto L (𝓝[S A.h] (x:ℂ)) (𝓝[S A.h] (μ x:ℂ)))
    (hComm:∀x:ℝ,∀ᶠ z in 𝓝[S A.h] (x:ℂ),A.P (L z)=F (A.P z))
    (p:Fin d→ℂ)(hPi:Injective p)(hPN:∀j,‖p j‖=1)(j₀:Fin d)
    (γ:Fin d→ℝ→ℂ)(hNear:∀j,∀ᶠ t in 𝓝[>] (0:ℝ),γ j t∈U\K)
    (hPhase:∀j,Tendsto (A.theta∘γ j) (𝓝[>] 0) (𝓝 (p j)))
    (hRet:∀j,Tendsto (A.theta∘F∘γ j) (𝓝[>] 0) (𝓝 (p j₀))):
    ∃a:ℝ,RA.axisPhase a=p j₀∧(∃l:ℤ,μ a=a+l)∧
      ∀x:ℝ,RA.axisPhase x∈range p↔∃l:ℤ,μ x=a+l:=by
  classical
  obtain ⟨a,ha⟩:=RA.axisPhase_onto_sphere (hPN j₀)
  have hRetMark(j:Fin d){x:ℝ}(hx:RA.axisPhase x=p j):RA.axisPhase (μ x)=p j₀:=
    tendsto_nhds_unique (actual_filtered_mark_return_low_germ A.exteriorPair A.chart.af
      (show U\K⊆Kᶜ from fun _ hz=>hz.2) RA RA (hL x) (hComm x) (hNear j) (hx.symm ▸ hPhase j)) (hRet j)
  have hA0:RA.axisPhase (μ a)=RA.axisPhase a:=(hRetMark j₀ ha).trans ha.symm
  have hAnchor:∃l:ℤ,μ a=a+l:=by
    obtain ⟨n,hn⟩:=RA.axisPhase_fibers.1 hA0
    exact ⟨-n,by push_cast;linarith⟩
  have hMark(j:Fin d){x:ℝ}(hx:RA.axisPhase x=p j):∃l:ℤ,μ x=μ a+l:=by
    obtain ⟨n,hn⟩:=RA.axisPhase_fibers.1 ((hRetMark j hx).trans (hRetMark j₀ ha).symm)
    exact ⟨-n,by push_cast;linarith⟩
  have hPick(j:Fin d):∃x:ℝ,x∈Ico a (a+1)∧RA.axisPhase x=p j:=by
    obtain ⟨v,hv⟩:=RA.axisPhase_onto_sphere (hPN j)
    obtain ⟨n,hl,hr⟩:=normalize_angle_interval a v
    exact ⟨v+n,⟨hl,hr⟩,(RA.axisPhase_period v n).trans hv⟩
  choose X hX using hPick
  let g:ℝ→ℝ:=fun z=>μ (a+z)-μ a
  let Y:Fin d→ℝ:=fun j=>X j-a
  have hg:StrictMono g:=by
    intro x y h
    change μ (a+x)-μ a<μ (a+y)-μ a
    exact sub_lt_sub_right (μm (by linarith)) _
  have hg0:g 0=0:=by simp[g]
  have hgp:∀x,g (x+1)=g x+(d:ℝ):=by intro x;dsimp[g];rw[←add_assoc,μp];ring
  have hY:∀j,Y j∈Ico (0:ℝ) 1:=fun j=>⟨by dsimp[Y];linarith[(hX j).1.1],by dsimp[Y];linarith[(hX j).1.2]⟩
  have hYi:Injective Y:=by
    intro i j h
    apply hPi
    have he:X i=X j:=by dsimp[Y] at h;linarith
    rw[←(hX i).2,←(hX j).2,he]
  have hYM(j:Fin d):∃l:ℤ,g (Y j)=l:=by
    obtain ⟨l,hl⟩:=hMark j (hX j).2
    refine ⟨l,?_⟩;dsimp[g,Y];rw[show a+(X j-a)=X j by ring,hl];ring
  have hComplete:=actual_complete_integer_mark_fiber hd hg hg0 hgp Y hY hYi hYM
  refine ⟨a,ha,hAnchor,?_⟩
  intro x;constructor
  · rintro ⟨j,hj⟩
    obtain ⟨l,hl⟩:=hMark j hj.symm
    obtain ⟨k,hk⟩:=hAnchor
    exact ⟨k+l,by rw[hl,hk];push_cast;ring⟩
  · rintro ⟨l,hl⟩
    obtain ⟨n,hnL,hnU⟩:=normalize_angle_interval a x
    let z:=x+(n:ℝ)-a
    have hz:z∈Ico (0:ℝ) 1:=by dsimp[z];constructor <;> linarith
    obtain ⟨k,hk⟩:=hAnchor
    have hInt:g z=(l+n*d-k:ℤ):=by
      dsimp[g,z]
      rw[show a+(x+(n:ℝ)-a)=x+n by ring,actual_real_return_integer_period μp,hl,hk]
      push_cast;ring
    obtain ⟨j,hj⟩:z∈range Y:=(hComplete z hz).1 ⟨_,hInt⟩
    have he:X j=x+n:=by dsimp[Y,z] at hj;linarith
    exact ⟨j,by rw[←(hX j).2,he,RA.axisPhase_period]⟩

end GeneralMultibrot.ActualDLLowGermCompleteMarkFibre
