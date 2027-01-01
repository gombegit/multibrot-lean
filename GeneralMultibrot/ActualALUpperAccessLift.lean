/- AL6.5 actual local annular upper access. The compact normalized
upper-band convergence and true fibers imply that the original
continuously followed lift approaches ONE finite upper mark.
The deck displacement cannot change on the actual terminal
parameter interval. -/
module
public import GeneralMultibrot.ActualALUpperBandCompletion
public import GeneralMultibrot.PrimitiveAccessExhaustion

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.ActualALUpperBandCompletion
noncomputable section
namespace GeneralMultibrot.ActualALUpperAccessLift
set_option maxHeartbeats 2600000

theorem actual_one_hole_upper_limit_from_physical {K U:Set ℂ}(hK:IsCompact K)(hU:IsOpen U)(hKU:K⊆U)
    {P:ℂ→ℂ}{h:ℝ}(A:AF (U\K) (𝓝ˢ K) P h)
    (hFib:∀z∈S h,∀w∈S h,P z=P w→∃n:ℤ,w=z+n)
    {Q:ℝ→ℂ}(Qc:Continuous Q)(Qfr:∀x,Q x∈frontier U)
    (Qfib:∀s t:ℝ,Q s=Q t↔∃n:ℤ,t=s+n)
    (Qlim:∀x:ℝ,Tendsto P (𝓝[S h] ((x:ℂ)+(h:ℂ)*Complex.I)) (𝓝 (Q x)))
    {ζ γ:ℝ→ℂ}(hζc:ContinuousOn ζ (Ioo 0 1))(hγc:ContinuousOn γ (Ioo 0 1))
    (hζ:MapsTo ζ (Ioo 0 1) (S h))(hP:∀t∈Ioo 0 1,P (ζ t)=γ t)
    {a:ℝ}(hγ:Tendsto γ (𝓝[<] (1:ℝ)) (𝓝 (Q a))):
    ∃b:ℝ,Q b=Q a∧Tendsto ζ (𝓝[<] (1:ℝ)) (𝓝[S h] ((b:ℂ)+h*Complex.I)):=by
  obtain ⟨g,hg,hgP⟩:=actual_upper_normalized_limit hK hU hKU A Qc Qfr Qfib Qlim hζ hP hγ
  let B:Set ℂ:={z|z.re∈Ioo (a-1/3) (a+1/3)∧z.im∈Ioo (h/2) h}
  have hB:IsOpen B:=(isOpen_Ioo.preimage continuous_re).inter (isOpen_Ioo.preimage continuous_im)
  have hBS:B⊆S h:=fun z hz=>⟨(half_pos A.h_pos).trans hz.2.1,hz.2.2⟩
  have hInj:InjOn P B:=by
    intro z hz w hw he
    obtain ⟨n,hn⟩:=hFib z (hBS hz) w (hBS hw) he
    have hRe:w.re=z.re+(n:ℝ):=by simpa using congrArg Complex.re hn
    have hn₁:(-1:ℝ)<(n:ℝ):=by linarith [hz.1.2,hw.1.1]
    have hn₂:(n:ℝ)<1:=by linarith [hz.1.1,hw.1.2]
    have hn₁':-1<n:=by exact_mod_cast hn₁
    have hn₂':n<1:=by exact_mod_cast hn₂
    have hn0:n=0:=by omega
    simpa [hn0] using hn.symm
  have hX:(a:ℂ)+h*Complex.I∈{z:ℂ|z.re∈Ioo (a-1/3) (a+1/3)∧h/2<z.im}:=by
    simp [half_lt_self A.h_pos]
  have hOpen:IsOpen {z:ℂ|z.re∈Ioo (a-1/3) (a+1/3)∧h/2<z.im}:=
    (isOpen_Ioo.preimage continuous_re).inter (isOpen_Ioi.preimage continuous_im)
  have hEv:∀ᶠ t:ℝ in 𝓝[<] (1:ℝ),g t∈B:=by
    filter_upwards [hg.eventually (hOpen.mem_nhds hX),Ioo_mem_nhdsLT one_pos] with t ht htI
    exact ⟨ht.1,ht.2,(hgP t htI).1.2⟩
  obtain ⟨W,hW,hWsub⟩:=mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hEv
  obtain ⟨ε,hε,hB'⟩:=Metric.mem_nhds_iff.mp hW
  let δ:=min ε 1
  have hδ:0<δ:=lt_min hε one_pos
  let D:=Ioo (1-δ) 1
  have hD1:D⊆Ioo (0:ℝ) 1:=fun t ht=>⟨by linarith [ht.1,min_le_right ε (1:ℝ)],ht.2⟩
  have hGood:∀t∈D,g t∈B:=by
    intro t ht
    have hMem:t∈ball (1:ℝ) ε:=by
      rw [mem_ball,Real.dist_eq,abs_of_neg (sub_neg.mpr ht.2)]
      dsimp[D,δ] at ht
      linarith [ht.1,min_le_left ε (1:ℝ)]
    exact hWsub ⟨hB' hMem,ht.2⟩
  obtain ⟨hI,Td⟩:=GeneralMultibrot.CanonicalQuadCore.inv_holo hB (A.diff.mono hBS) hInj
  let T:=invFunOn P B
  have hgC:ContinuousOn g D:=by
    refine (Td.continuousOn.comp (hγc.mono hD1)
      (fun t ht=>⟨g t,hGood t ht,(hgP t (hD1 ht)).2.1⟩)).congr ?_
    intro t ht
    change g t=T (γ t)
    rw [←(hgP t (hD1 ht)).2.1]
    exact (hInj.leftInvOn_invFunOn (hGood t ht)).symm
  let L:ℝ→ℝ:=fun t=>(ζ t-g t).re
  have hLc:ContinuousOn L D:=continuous_re.continuousOn.comp ((hζc.mono hD1).sub hgC) (mapsTo_univ _ _)
  have hInt(t:ℝ)(ht:t∈D):∃n:ℤ,L t=n:=by
    obtain ⟨n,hn⟩:=(hgP t (hD1 ht)).2.2
    exact ⟨n,by dsimp[L];rw [hn];simp⟩
  let t₀:ℝ:=1-δ/2
  have ht₀:t₀∈D:=by dsimp [t₀,D];constructor <;> linarith
  obtain ⟨n,hn⟩:=hInt t₀ ht₀
  have hShift(t:ℝ)(ht:t∈D):ζ t=g t+n:=by
    obtain ⟨m,hm⟩:=(hgP t (hD1 ht)).2.2
    have he:=GeneralMultibrot.PrimitiveAccessExhaustion.integer_continuous_constant
      isPreconnected_Ioo hLc hInt ht ht₀
    have hM:L t=(m:ℝ):=by dsimp[L];rw [hm];simp
    rw [hM,hn] at he
    have he':m=n:=by exact_mod_cast he
    rwa [he'] at hm
  refine ⟨a+n,(Qfib a (a+n)).2 ⟨n,rfl⟩ |>.symm,tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩⟩
  · have hl:=hg.add_const (n:ℂ)
    have hl':Tendsto (fun t=>g t+(n:ℂ)) (𝓝[<] (1:ℝ)) (𝓝 (((a+(n:ℝ):ℝ):ℂ)+h*Complex.I)):=by
      push_cast
      simpa [add_assoc,add_comm,add_left_comm] using hl
    refine hl'.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show 1-δ<1 by linarith)] with t ht
    exact (hShift t ht).symm
  · filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
    exact hζ ht

end GeneralMultibrot.ActualALUpperAccessLift
