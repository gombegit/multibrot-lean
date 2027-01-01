/- AL6.5 auxiliary. Actual annular chart continues continuously
to its outer Jordan line on each closed upper band. Compact
upper bands identify the unique lift approaching a given
physical cap point, including its exact deck-normalized real
coordinate. No boundary extension on the inner flower. -/
module
public import GeneralMultibrot.CanonicalActualOneHoleVerticalCut
public import GeneralMultibrot.ActualALGateBoundaryLift

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
noncomputable section
namespace GeneralMultibrot.ActualALUpperBandCompletion
set_option maxHeartbeats 2400000

def upperBandMap (P:ℂ→ℂ)(Q:ℝ→ℂ)(h:ℝ)(z:ℂ):ℂ:=if z.im=h then Q z.re else P z

/-- Continuous actual map on the upper closed band, holomorphic
in its interior and with the genuine Jordan limit at height h. -/
theorem actual_upper_band_continuous {Y:Set ℂ}{N:Filter ℂ}{P:ℂ→ℂ}{h:ℝ}
    (A:AF Y N P h){Q:ℝ→ℂ}(Qc:Continuous Q)
    (Qlim:∀x:ℝ,Tendsto P (𝓝[S h] ((x:ℂ)+(h:ℂ)*Complex.I)) (𝓝 (Q x))) :
    ContinuousOn (upperBandMap P Q h) {z:ℂ|h/2≤z.im∧z.im≤h}:=by
  let D:Set ℂ:={z|h/2≤z.im∧z.im≤h}
  let U:Set ℂ:=D∩{z|z.im<h}
  let T:Set ℂ:=D∩{z|z.im=h}
  have he:D=U∪T:=by
    ext z;constructor
    · intro hz
      rcases hz.2.lt_or_eq with hl|he
      · exact Or.inl ⟨hz,hl⟩
      · exact Or.inr ⟨hz,he⟩
    · rintro (hz|hz)
      · exact hz.1
      · exact hz.1
  have hUS:U⊆S h:=fun z hz=>⟨(half_pos A.h_pos).trans_le hz.1.1,hz.2⟩
  intro z hz
  change ContinuousWithinAt (upperBandMap P Q h) D z
  by_cases hzH:z.im=h
  · have hzRep:z=(z.re:ℂ)+h*Complex.I:=by apply Complex.ext <;> simp [hzH]
    have hU:Tendsto (upperBandMap P Q h) (𝓝[U] z) (𝓝 (Q z.re)):=by
      have hL:=Qlim z.re
      rw [←hzRep] at hL
      refine (hL.mono_left (nhdsWithin_mono _ hUS)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      have he:w.im<h:=hw.2
      simp [upperBandMap,he.ne]
    have hT:Tendsto (upperBandMap P Q h) (𝓝[T] z) (𝓝 (Q z.re)):=by
      refine ((Qc.comp continuous_re).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      have he:w.im=h:=hw.2
      simp [upperBandMap,he]
    have hU':ContinuousWithinAt (upperBandMap P Q h) U z:=by
      simpa [ContinuousWithinAt,upperBandMap,hzH] using hU
    have hT':ContinuousWithinAt (upperBandMap P Q h) T z:=by
      simpa [ContinuousWithinAt,upperBandMap,hzH] using hT
    rw [he]
    exact hU'.union hT'
  · have hS:z∈S h:=⟨(half_pos A.h_pos).trans_le hz.1,lt_of_le_of_ne hz.2 hzH⟩
    have hP:=A.diff.continuousOn.continuousAt ((isOpen_S _).mem_nhds hS)
    have hEq:∀ᶠ w in 𝓝 z,P w=upperBandMap P Q h w:=by
      filter_upwards [(continuous_im.tendsto z).eventually (gt_mem_nhds hS.2)] with w hw
      simp [upperBandMap,hw.ne]
    exact (hP.congr hEq).continuousWithinAt

/-- A genuine physical approach to the outer boundary has one
normalized lift close to the actual chosen Jordan boundary mark;
normalizing by an integer deck turn is valid before making any
continuity assertion for the normalized path. -/
theorem actual_upper_normalized_limit {K U:Set ℂ}(hK:IsCompact K)(hU:IsOpen U)(hKU:K⊆U)
    {P:ℂ→ℂ}{h:ℝ}(A:AF (U\K) (𝓝ˢ K) P h)
    {Q:ℝ→ℂ}(Qc:Continuous Q)(Qfr:∀x,Q x∈frontier U)
    (Qfib:∀s t:ℝ,Q s=Q t↔∃n:ℤ,t=s+n)
    (Qlim:∀x:ℝ,Tendsto P (𝓝[S h] ((x:ℂ)+(h:ℂ)*Complex.I)) (𝓝 (Q x)))
    {ζ γ:ℝ→ℂ}(hζ:MapsTo ζ (Ioo 0 1) (S h))(hP:∀t∈Ioo 0 1,P (ζ t)=γ t)
    {a:ℝ}(hγ:Tendsto γ (𝓝[<] (1:ℝ)) (𝓝 (Q a))):
    ∃g:ℝ→ℂ,Tendsto g (𝓝[<] (1:ℝ)) (𝓝 ((a:ℂ)+h*Complex.I))∧
      (∀t∈Ioo 0 1,g t∈S h∧P (g t)=γ t∧∃n:ℤ,ζ t=g t+n):=by
  let g:ℝ→ℂ:=fun t=>ζ t-(⌊(ζ t).re-(a-1/2)⌋:ℤ)
  have hg(t:ℝ)(ht:t∈Ioo (0:ℝ) 1):g t∈S h∧P (g t)=γ t∧∃n:ℤ,ζ t=g t+n:=by
    let n:ℤ:=⌊(ζ t).re-(a-1/2)⌋
    have he:g t=ζ t+(-n:ℤ):=by dsimp[g,n];push_cast;ring
    refine ⟨he.symm ▸ add_mem (hζ ht) (-n),?_,⟨n,?_⟩⟩
    · rw [he,A.per (hζ ht) (-n),hP t ht]
    · rw [he]
      push_cast
      ring
  obtain ⟨C,hCc,hCU,hC⟩:=actual_one_hole_outer_height hK hU hKU A (half_pos A.h_pos) (half_lt_self A.h_pos)
  have hOut:Q a∉U:=by
    have f:=Qfr a
    rw [hU.frontier_eq] at f
    exact f.2
  have hEv:∀ᶠ t:ℝ in 𝓝[<] (1:ℝ),h/2<(g t).im:=by
    filter_upwards [hγ.eventually (hCc.isClosed.isOpen_compl.mem_nhds (fun h=>hOut (hCU h))),
      Ioo_mem_nhdsLT one_pos] with t ht htI
    exact lt_of_not_ge (fun he=>ht ((hg t htI).2.1 ▸ hC _ (hg t htI).1 he))
  let B:Set ℂ:={z|z.re∈Icc (a-1/2) (a+1/2)∧z.im∈Icc (h/2) h}
  have hBc:IsCompact B:=by
    rw [show B=(Complex.equivRealProdCLM.toHomeomorph) ⁻¹' (Icc (a-1/2) (a+1/2)×ˢIcc (h/2) h) from rfl]
    exact Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr (isCompact_Icc.prod isCompact_Icc)
  have hGc:∀ᶠ t:ℝ in 𝓝[<] (1:ℝ),g t∈B:=by
    filter_upwards [hEv,Ioo_mem_nhdsLT one_pos] with t ht htI
    have hFloor:=Int.floor_le ((ζ t).re-(a-1/2))
    have hFloor':=(Int.lt_floor_add_one ((ζ t).re-(a-1/2)))
    refine ⟨?_,⟨ht.le,(hg t htI).1.2.le⟩⟩
    dsimp [g]
    exact ⟨by linarith,by linarith⟩
  let R:=upperBandMap P Q h
  have hR:ContinuousOn R B:=(actual_upper_band_continuous A Qc Qlim).mono (fun z hz=>hz.2)
  have hUnique(z:ℂ)(hz:z∈B)(he:R z=Q a):z=(a:ℂ)+h*Complex.I:=by
    by_cases hi:z.im=h
    · have he':Q z.re=Q a:=by simpa [R,upperBandMap,hi] using he
      obtain ⟨n,hn⟩:=(Qfib a z.re).1 he'.symm
      have hn₁:(-1:ℝ)<(n:ℝ):=by linarith [hz.1.1]
      have hn₂:(n:ℝ)<1:=by linarith [hz.1.2]
      have hn₁':-1<n:=by exact_mod_cast hn₁
      have hn₂':n<1:=by exact_mod_cast hn₂
      have hn0:n=0:=by omega
      apply Complex.ext <;> simp [hi,hn,hn0]
    · have hzS:z∈S h:=⟨(half_pos A.h_pos).trans_le hz.2.1,lt_of_le_of_ne hz.2.2 hi⟩
      have he':P z=Q a:=by simpa [R,upperBandMap,hi] using he
      exact False.elim (hOut (he' ▸ (A.maps hzS).1))
  refine ⟨g,?_,hg⟩
  apply tendsto_def.mpr
  intro W hW
  obtain ⟨O,hOW,hOo,hIn⟩:=_root_.mem_nhds_iff.mp hW
  let D:=B\O
  have hDc:IsCompact D:=hBc.diff hOo
  have hRD:IsCompact (R '' D):=hDc.image_of_continuousOn (hR.mono sdiff_subset)
  have hNo:Q a∉R '' D:=by
    rintro ⟨z,⟨hz,hzO⟩,he⟩
    exact hzO (hUnique z hz he ▸ hIn)
  have hγOut:∀ᶠ t:ℝ in 𝓝[<] (1:ℝ),γ t∉R '' D:=
    hγ.eventually (hRD.isClosed.isOpen_compl.mem_nhds hNo)
  filter_upwards [hGc,hγOut,Ioo_mem_nhdsLT one_pos] with t ht ht' htI
  apply hOW
  by_contra hn
  apply ht'
  refine ⟨g t,⟨ht,hn⟩,?_⟩
  change upperBandMap P Q h (g t)=γ t
  rw [upperBandMap,if_neg (hg t htI).1.2.ne,(hg t htI).2.1]

end GeneralMultibrot.ActualALUpperBandCompletion
