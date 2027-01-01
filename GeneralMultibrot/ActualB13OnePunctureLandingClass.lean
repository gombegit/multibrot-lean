/- Proper landed classes to a single marked point in a genuine
disk. A terminal winding can be erased continuously because
the ENTIRE radial tail tends to the removed terminal point.
There is no assumption of a finite turning number or of a
continuous argument at the puncture. This is not valid for
an earlier nonterminal mark. -/
module
public import GeneralMultibrot.ActualB13LandedPathClassOperations
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function
namespace GeneralMultibrot.ActualB13LandedPathClass
set_option maxHeartbeats 2200000
local notation "I₁"=>Icc (0:ℝ) 1
local notation "I₀"=>Ico (0:ℝ) 1
local notation "𝔻"=>ball (0:ℂ) 1

/-- In a convex cell containing its only marked point 0,
continuing along the original path for the first fraction
and contracting the remaining radial part gives a homotopy to
the literal straight landing. Formula is continuous even at
(0,1), where the denominator vanishes, by the norm bound. -/
theorem actual_sole_puncture_convex_landing {V:Set ℂ}(hV:Convex ℝ V)(hV0:(0:ℂ)∈V)
    {a:ℂ}{g:ℝ→ℂ}(G:LandedPath (V\{0}) a 0 g):
    Lnd (V\{0}) g (fun t:ℝ=>(1-t) • a):=by
  let y:=fun z:ℝ×ℝ=>(1-z.1)*z.2
  let r:=fun z:ℝ×ℝ=>(1-z.2)/(1-y z)
  let F:=fun z:ℝ×ℝ=>r z • g (y z)
  let Q:=I₁×ˢI₁
  have hy:Continuous y:=by dsimp[y];fun_prop
  have hyB:∀z∈Q,0≤y z∧y z≤z.2:=by
    intro z hz
    refine ⟨mul_nonneg (sub_nonneg.2 hz.1.2) hz.2.1,?_⟩
    exact mul_le_of_le_one_left hz.2.1 (by linarith[hz.1.1])
  have hyM:MapsTo y Q I₁:=fun z hz=>⟨(hyB z hz).1,(hyB z hz).2.trans hz.2.2⟩
  have hrB:∀z∈Q,0≤r z∧r z≤1:=by
    intro z hz
    have hNum:0≤1-z.2:=sub_nonneg.2 hz.2.2
    have hDen:0≤1-y z:=sub_nonneg.2 (hyM hz).2
    refine ⟨div_nonneg hNum hDen,?_⟩
    by_cases e:1-y z=0
    · simp[r,e]
    · apply (div_le_iff₀ (lt_of_le_of_ne hDen (Ne.symm e))).2
      have hh:1-z.2≤1-y z:=sub_le_sub_left (hyB z hz).2 1
      simpa using hh
  have hNorm:∀z∈Q,‖F z‖≤‖g (y z)‖:=by
    intro z hz
    rw[show F z=r z • g (y z) from rfl,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hrB z hz).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hrB z hz).2
  have hcG:ContinuousOn (g∘y) Q:=G.1.comp hy.continuousOn hyM
  have hFc:ContinuousOn F Q:=by
    intro z hz
    by_cases e:1-y z=0
    · have hy1:y z=1:=by linarith
      have hFz:F z=0:=by
        change ((1-z.2)/(1-y z):ℝ) • g (y z)=0
        rw[e,div_zero,zero_smul]
      rw[Metric.continuousWithinAt_iff]
      intro ε hε
      obtain ⟨δ,hδ,hLocal⟩:=Metric.continuousWithinAt_iff.1 (hcG z hz) ε hε
      refine ⟨δ,hδ,?_⟩
      intro w hw hzw
      have hB:=hLocal hw hzw
      have hB':‖g (y w)‖<ε:=by simpa[Function.comp_apply,hy1,G.2.2.2,dist_zero_right] using hB
      rw[hFz,dist_zero_right]
      exact (hNorm w hw).trans_lt hB'
    · have hr:ContinuousAt r z:=
        ((continuous_const.sub continuous_snd).continuousAt.div
          (continuous_const.sub hy).continuousAt e)
      exact hr.continuousWithinAt.smul (hcG z hz)
  have hMp:MapsTo F (I₁×ˢI₀) (V\{0}):=by
    intro z hz
    have hzQ:z∈Q:=⟨hz.1,landed_sub hz.2⟩
    have hy0:y z∈I₀:=⟨(hyB z hzQ).1,(hyB z hzQ).2.trans_lt hz.2.2⟩
    have hg:=G.2.1 hy0
    have hr:0<r z:=div_pos (sub_pos.2 hz.2.2) (sub_pos.2 hy0.2)
    refine ⟨?_,?_⟩
    · have hr1:= (hrB z hzQ).2
      have he:1-r z+r z=1:=by ring
      simpa[F] using hV hV0 hg.1 (sub_nonneg.2 hr1) hr.le he
    · have hne:g (y z)≠0:=fun h=>hg.2 (mem_singleton_iff.2 h)
      intro h
      exact (smul_ne_zero hr.ne' hne) (mem_singleton_iff.1 h)
  refine ⟨F,hFc,hMp,?_,?_⟩
  · intro t ht
    constructor
    · by_cases e:t=1
      · simp[F,r,y,e,G.2.2.2]
      · have hDen:1-t≠0:=sub_ne_zero.2 (Ne.symm e)
        simp only[F,r,y,sub_zero,one_mul]
        rw[div_self hDen,one_smul]
    · simp[F,r,y,G.2.2.1]
  · intro s hs
    simp[F,r,y,G.2.2.1,G.2.2.2]

theorem actual_sole_puncture_convex_class {V:Set ℂ}(hV:Convex ℝ V)(hV0:(0:ℂ)∈V)
    {a:ℂ}{g h:ℝ→ℂ}(G:LandedPath (V\{0}) a 0 g)(H:LandedPath (V\{0}) a 0 h):
    Lnd (V\{0}) g h:=
  (actual_sole_puncture_convex_landing hV hV0 G).trans
    (actual_sole_puncture_convex_landing hV hV0 H).symm

/-- The chosen true open physical cell admits a genuine
disk chart taking its marked point to 0. For two physical
landed tails avoiding the finite prefix before the endpoint,
the entire homotopy stays in the actual cell minus that ONE
mark. No mapping of a compact continuum by the global QC
comparison is required. -/
theorem actual_single_marked_disk_class {U P:Set ℂ}{a b:ℂ}{Φ Ψ:ℂ→ℂ}
    (hΦ:ContinuousOn Φ 𝔻)(hΨ:ContinuousOn Ψ U)
    (hΦm:MapsTo Φ 𝔻 U)(hΨm:MapsTo Ψ U 𝔻)
    (hLeft:∀z∈𝔻,Ψ (Φ z)=z)(hRight:∀z∈U,Φ (Ψ z)=z)
    (h0:Φ 0=b)(hP:U∩P⊆{b})
    {g h:ℝ→ℂ}(G:LandedPath (U\{b}) a b g)(H:LandedPath (U\{b}) a b h)
    (hb:b∈U):
    Lnd Pᶜ g h:=by
  have hΨ0:Ψ b=0:=h0 ▸ hLeft 0 (mem_ball_self one_pos)
  have hFull(k:ℝ→ℂ)(K:LandedPath (U\{b}) a b k):MapsTo k I₁ U:=by
    intro t ht
    by_cases e:t=1
    · rw[e,K.2.2.2];exact hb
    · exact (K.2.1 ⟨ht.1,lt_of_le_of_ne ht.2 e⟩).1
  have lift(k:ℝ→ℂ)(K:LandedPath (U\{b}) a b k):
      LandedPath (𝔻\{0}) (Ψ a) 0 (Ψ∘k):=by
    refine ⟨hΨ.comp K.1 (hFull _ K),?_,by simp[K.2.2.1],by simp[K.2.2.2,hΨ0]⟩
    intro t ht
    have he:=K.2.1 ht
    refine ⟨hΨm he.1,?_⟩
    intro hbad
    exact he.2 (mem_singleton_iff.2 (by rw[←hRight _ he.1,show Ψ (k t)=0 from mem_singleton_iff.1 hbad,h0]))
  have hMap:MapsTo Φ (𝔻\{0}) Pᶜ:=by
    intro z hz hbad
    have e:Φ z=b:=hP ⟨hΦm hz.1,hbad⟩
    exact hz.2 (mem_singleton_iff.2 (by rw[←hLeft _ hz.1,e,hΨ0]))
  have C:=actual_sole_puncture_convex_class (convex_ball (0:ℂ) 1) (mem_ball_self one_pos) (lift _ G) (lift _ H)
  have D:=C.compOn hΦ sdiff_subset (by simpa[H.2.2.2,G.2.2.2,hΨ0] using (mem_ball_self (zero_lt_one:0<(1:ℝ)) : (0:ℂ)∈𝔻)) hMap
  exact D.congr (fun t ht=>hRight _ (hFull _ G ht)) (fun t ht=>hRight _ (hFull _ H ht))

end GeneralMultibrot.ActualB13LandedPathClass
