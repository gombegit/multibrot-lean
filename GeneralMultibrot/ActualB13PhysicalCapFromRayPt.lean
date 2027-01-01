/- The same actual raw angular cap directly from rayPt. The
earlier physicalStrip and loop-coordinate modules are not yet
rebuilt; this proof deliberately uses the literal Böttcher
ray and elementary angle/height formula. A later short
definitional bridge identifies the original actual cap. -/
module
public import GeneralMultibrot.ActualDynamicalRayOrder
public import GeneralMultibrot.ActualRayReturnOrder
public import GeneralMultibrot.ActualParameterBoettcher
public import GeneralMultibrot.ActualB13FiniteHorizonPaths
public import GeneralMultibrot.ActualB13LandedPathClassOperations
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualB13LandedPathClass GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3400000

def directPhysicalStrip {d:ℕ}(hd:2≤d)(c:ℂ)(q:ℝ×ℝ):ℂ:=
  rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle q.2) q.1

theorem directPhysicalStrip_green {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {q:ℝ×ℝ}(hq:0<q.1):greenPotential d c (directPhysicalStrip hd c q)=q.1:=
  ray_green hd (globalChart d hd) hc (norm_phaseAngle _) hq

theorem continuousOn_directPhysicalStrip {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d):
    ContinuousOn (directPhysicalStrip hd c) {q:ℝ×ℝ|0<q.1}:=by
  let F:=fun q:ℝ×ℝ=>(c,(Real.exp q.1:ℂ)*phaseAngle q.2)
  have hC:Continuous F:=by dsimp[F,phaseAngle];fun_prop
  exact (globalChart d hd).chi_cont.comp hC.continuousOn
    (fun q hq=>ray_target hd hc (norm_phaseAngle q.2) hq)

theorem directPhysicalStrip_iterate {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {q:ℝ×ℝ}(hq:0<q.1)(n:ℕ):
    (criticalIter d c)^[n] (directPhysicalStrip hd c q)=
      directPhysicalStrip hd c ((d:ℝ)^n*q.1,(d:ℝ)^n*q.2):=by
  rw[directPhysicalStrip,map_iterate_ray hd (globalChart d hd) hc (norm_phaseAngle _) hq n,directPhysicalStrip]
  rw[show (d:ℝ)^n*q.2=(d^n:ℕ)*q.2 by norm_cast,phaseAngle_pow]

def directCapAngle (φ θ s : ℝ) : ℝ := φ + (θ - φ) * max 0 (min 1 (3 * s - 1))
/-- the potential along the loop -/
def directCapPotential (s : ℝ) : ℝ := min (1 / 2) (min s (1 - s))

lemma directCapPotential_mem {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : directCapPotential s ∈ Ioo (0 : ℝ) 1 := ⟨lt_min (by norm_num) (lt_min hs.1 (by linarith [hs.2])), (min_le_left _ _).trans_lt (by norm_num)⟩
lemma directCapAngle_mem {φ θ : ℝ} (h : φ ≤ θ) (s : ℝ) : directCapAngle φ θ s ∈ Icc φ θ := by
  have h1 : 0 ≤ max 0 (min 1 (3 * s - 1)) := le_max_left _ _
  have h2 : max 0 (min 1 (3 * s - 1)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have h3 : 0 ≤ θ - φ := by linarith
  unfold directCapAngle; constructor <;> nlinarith
lemma directCap_beg (φ θ : ℝ) {s : ℝ} (h2 : s ≤ 1 / 3) : directCapAngle φ θ s = φ ∧ directCapPotential s = s := by
  rw [directCapAngle, directCapPotential, max_eq_left ((min_le_right _ _).trans (by linarith)), min_eq_left (by linarith : s ≤ 1 - s), min_eq_right (by linarith)]
  exact ⟨by ring, rfl⟩
lemma directCap_end (φ θ : ℝ) {s : ℝ} (h1 : 2 / 3 ≤ s) : directCapAngle φ θ s = θ ∧ directCapPotential s = 1 - s := by
  rw [directCapAngle, directCapPotential, min_eq_left (by linarith : (1 : ℝ) ≤ 3 * s - 1), max_eq_right zero_le_one, min_eq_right (by linarith : 1 - s ≤ s), min_eq_right (by linarith)]
  exact ⟨by ring, rfl⟩


def directLandedPhysicalRay {d:ℕ}(hd:2≤d)(c a:ℂ)(θ:ℝ)(t:ℝ):ℂ:=
  if t=0 then a else directPhysicalStrip hd c (t,θ)

theorem actual_direct_landed_ray_continuous {d:ℕ}(hd:2≤d){c a:ℂ}(hc:c∈multibrotSet d)
    {θ:ℝ}(hθ:θ∈landingAngles d hd c a){ε:ℝ}(hε:0<ε):
    ContinuousOn (directLandedPhysicalRay hd c a θ) (Ico 0 ε):=by
  have ht:Tendsto (fun t=>directPhysicalStrip hd c (t,θ)) (𝓝[>] 0) (𝓝 a):=by
    exact hθ
  let γ:=directLandedPhysicalRay hd c a θ
  have hL:Tendsto γ (𝓝[>] 0) (𝓝 a):=ht.congr' (by
    filter_upwards[self_mem_nhdsWithin] with t ht
    simp[γ,directLandedPhysicalRay,ne_of_gt (show 0<t from ht)])
  intro t ht'
  rcases ht'.1.eq_or_lt with rfl|hpos
  · have hCW:ContinuousWithinAt γ (Ioo 0 ε) 0:=by
      rw[ContinuousWithinAt,nhdsWithin_Ioo_eq_nhdsGT hε]
      simpa[γ,directLandedPhysicalRay] using hL
    have hI:insert (0:ℝ) (Ioo 0 ε)=Ico 0 ε:=by
      ext t; simp only[mem_insert_iff,mem_Ioo,mem_Ico];constructor
      · rintro (rfl|h);exact ⟨le_rfl,hε⟩;exact ⟨h.1.le,h.2⟩
      · intro h;rcases h.1.eq_or_lt with H|H;exact Or.inl H.symm;exact Or.inr ⟨H,h.2⟩
    rw[←hI]
    exact continuousWithinAt_insert_self.2 hCW
  · have hCI:ContinuousOn (fun t:ℝ=>directPhysicalStrip hd c (t,θ)) (Ioi 0):=
      (continuousOn_directPhysicalStrip hd hc).comp (continuous_id.prodMk continuous_const).continuousOn (fun t ht=>ht)
    have hC:ContinuousWithinAt (fun t:ℝ=>directPhysicalStrip hd c (t,θ)) (Ioi 0) t:=hCI t hpos
    have hAt:ContinuousAt (fun t:ℝ=>directPhysicalStrip hd c (t,θ)) t:=
      hC.continuousAt (Ioi_mem_nhds hpos)
    have hEq:γ=ᶠ[𝓝 t] fun s=>directPhysicalStrip hd c (s,θ):=by
      filter_upwards[Ioi_mem_nhds hpos] with s hs
      simp[γ,directLandedPhysicalRay,ne_of_gt hs]
    exact (hAt.congr hEq.symm).continuousWithinAt


def directPhysicalRankCap {d:ℕ}(hd:2≤d)(c x y:ℂ)(A B h:ℝ)(t:ℝ):ℂ:=
  if t=0 then x else if t=1 then y else
    directPhysicalStrip hd c (h*directCapPotential t,directCapAngle A B t)

theorem actual_direct_physical_rank_cap_height_homotopy {d:ℕ}(hd:2≤d){c x y:ℂ}
    (hc:c∈multibrotSet d){A B h₀ h₁:ℝ}(hA:A∈landingAngles d hd c x)
    (hB:B∈landingAngles d hd c y)(hh₀:0<h₀)(hh₁:0<h₁)
    {Z:Set ℂ}(hZ:Z⊆filledJuliaSet d c)(hx:x∉Z)(hy:y∉Z):
    let I:=Icc (0:ℝ) 1
    ∃H:ℝ×ℝ→ℂ,ContinuousOn H (I×ˢI)∧
      (∀t∈I,H (0,t)=directPhysicalRankCap hd c x y A B h₀ t)∧
      (∀t∈I,H (1,t)=directPhysicalRankCap hd c x y A B h₁ t)∧
      (∀s∈I,H (s,0)=x∧H (s,1)=y)∧
      ∀z∈I×ˢI,H z∈Zᶜ:=by
  intro I
  let h:=fun s:ℝ=>(1-s)*h₀+s*h₁
  let H:=fun z:ℝ×ℝ=>directPhysicalRankCap hd c x y A B (h z.1) z.2
  have hh:∀s∈I,0<h s:=by
    intro s hs
    dsimp[h]
    by_cases h₀s:s=0
    · simp[h₀s,hh₀]
    · have hs':0<s:=lt_of_le_of_ne hs.1 (Ne.symm h₀s)
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hs.2) hh₀.le) (mul_pos hs' hh₁)
  let M:=max h₀ h₁+1
  have hM:0<M:=by dsimp[M];have:=le_max_left h₀ h₁;linarith
  have hhM:∀s∈I,h s<M:=by
    intro s hs
    have H₀:=mul_le_mul_of_nonneg_left (le_max_left h₀ h₁) (sub_nonneg.2 hs.2)
    have H₁:=mul_le_mul_of_nonneg_left (le_max_right h₀ h₁) hs.1
    dsimp[h,M]
    have he:(1-s)*max h₀ h₁+s*max h₀ h₁=max h₀ h₁:=by ring
    linarith
  have hhc:Continuous h:=by dsimp[h];fun_prop
  let L:=I×ˢIcc (0:ℝ) (1/3)
  let R:=I×ˢIcc (2/3:ℝ) 1
  let C:=I×ˢIcc (1/3:ℝ) (2/3)
  have hLeft:ContinuousOn H L:=by
    have hf:Continuous (fun z:ℝ×ℝ=>h z.1*z.2):=(hhc.comp continuous_fst).mul continuous_snd
    have hm:MapsTo (fun z:ℝ×ℝ=>h z.1*z.2) L (Ico 0 M):=by
      intro z hz
      refine ⟨mul_nonneg (hh _ hz.1).le hz.2.1,?_⟩
      exact (mul_le_of_le_one_right (hh _ hz.1).le (hz.2.2.trans (by norm_num))).trans_lt (hhM _ hz.1)
    refine ((actual_direct_landed_ray_continuous hd hc hA hM).comp hf.continuousOn hm).congr ?_
    intro z hz
    by_cases ht:z.2=0
    · simp[H,directPhysicalRankCap,directLandedPhysicalRay,ht]
    · have ht':z.2≠1:=by linarith[hz.2.2]
      have hG:h z.1*z.2≠0:=mul_ne_zero (hh _ hz.1).ne' ht
      obtain ⟨hP,hθ⟩:=directCap_beg A B hz.2.2
      simp[H,directPhysicalRankCap,directLandedPhysicalRay,ht,ht',hG,hP,hθ]
  have hRight:ContinuousOn H R:=by
    have hf:Continuous (fun z:ℝ×ℝ=>h z.1*(1-z.2)):=(hhc.comp continuous_fst).mul (continuous_const.sub continuous_snd)
    have hm:MapsTo (fun z:ℝ×ℝ=>h z.1*(1-z.2)) R (Ico 0 M):=by
      intro z hz
      refine ⟨mul_nonneg (hh _ hz.1).le (sub_nonneg.2 hz.2.2),?_⟩
      exact (mul_le_of_le_one_right (hh _ hz.1).le (by linarith[hz.2.1])).trans_lt (hhM _ hz.1)
    refine ((actual_direct_landed_ray_continuous hd hc hB hM).comp hf.continuousOn hm).congr ?_
    intro z hz
    by_cases ht:z.2=1
    · simp[H,directPhysicalRankCap,directLandedPhysicalRay,ht]
    · have ht':z.2≠0:=by linarith[hz.2.1]
      have hG:h z.1*(1-z.2)≠0:=mul_ne_zero (hh _ hz.1).ne' (sub_ne_zero.2 (Ne.symm ht))
      obtain ⟨hP,hθ⟩:=directCap_end A B hz.2.1
      simp[H,directPhysicalRankCap,directLandedPhysicalRay,ht,ht',hG,hP,hθ]
  have hMid:ContinuousOn H C:=by
    let F:=fun z:ℝ×ℝ=>(h z.1*directCapPotential z.2,directCapAngle A B z.2)
    have hF:Continuous F:=by dsimp[F,h,directCapPotential,directCapAngle];fun_prop
    have hM':MapsTo F C (Ioi (0:ℝ)×ˢ(univ:Set ℝ)):=by
      intro z hz
      refine ⟨mul_pos (hh _ hz.1) (directCapPotential_mem ⟨by linarith[hz.2.1],by linarith[hz.2.2]⟩).1,mem_univ _⟩
    refine ((continuousOn_directPhysicalStrip hd hc).comp hF.continuousOn (fun z hz=>(hM' hz).1)).congr ?_
    intro z hz
    simp[H,directPhysicalRankCap,F,show z.2≠0 by linarith[hz.2.1],show z.2≠1 by linarith[hz.2.2]]
  have hLc:IsClosed L:=isClosed_Icc.prod isClosed_Icc
  have hRc:IsClosed R:=isClosed_Icc.prod isClosed_Icc
  have hCc:IsClosed C:=isClosed_Icc.prod isClosed_Icc
  have hCover:I×ˢI=(L∪C)∪R:=by
    ext z
    constructor
    · intro hz
      by_cases h:z.2≤1/3
      · exact Or.inl (Or.inl ⟨hz.1,hz.2.1,h⟩)
      by_cases h':z.2≤2/3
      · exact Or.inl (Or.inr ⟨hz.1,le_of_not_ge h,h'⟩)
      · exact Or.inr ⟨hz.1,le_of_not_ge h',hz.2.2⟩
    · rintro ((hz|hz)|hz)
      · exact ⟨hz.1,hz.2.1,hz.2.2.trans (by norm_num)⟩
      · exact ⟨hz.1,by linarith[hz.2.1],by linarith[hz.2.2]⟩
      · exact ⟨hz.1,by linarith[hz.2.1],hz.2.2⟩
  have hHc:ContinuousOn H (I×ˢI):=by
    rw[hCover]
    exact (hLeft.union_of_isClosed hMid hLc hCc).union_of_isClosed hRight (hLc.union hCc) hRc
  refine ⟨H,hHc,?_,?_,?_,?_⟩
  · intro t ht;dsimp[H,h];simp
  · intro t ht;dsimp[H,h];simp
  · intro s hs;simp[H,directPhysicalRankCap]
  · intro z hz
    by_cases ht:z.2=0
    · simpa[H,directPhysicalRankCap,ht] using hx
    by_cases ht':z.2=1
    · simpa[H,directPhysicalRankCap,ht,ht'] using hy
    have hP:0<h z.1*directCapPotential z.2:=mul_pos (hh _ hz.1)
      (directCapPotential_mem ⟨lt_of_le_of_ne hz.2.1 (Ne.symm ht),lt_of_le_of_ne hz.2.2 ht'⟩).1
    intro hZ'
    have he:=greenPotential_zero_of_mem_filled hd (hZ hZ')
    rw[show H z=directPhysicalStrip hd c (h z.1*directCapPotential z.2,directCapAngle A B z.2) by simp[H,directPhysicalRankCap,ht,ht'],
      directPhysicalStrip_green hd hc hP] at he
    exact hP.ne' he


/-- Only the two genuine endpoint ray maps, and the true common
outer exterior chart above H, are needed to match a literal
height-raised raw cap. -/
theorem actual_direct_physical_rank_cap_high_alignment {d:ℕ}(hd:2≤d)
    {a b x y x' y':ℂ}{A B h H:ℝ}(hh:0<h)(hH:H≤h/3)
    {Q:ℂ→ℂ}
    (hA:∀t≥0,Q (directLandedPhysicalRay hd a x A t)=directLandedPhysicalRay hd b x' A t)
    (hB:∀t≥0,Q (directLandedPhysicalRay hd a y B t)=directLandedPhysicalRay hd b y' B t)
    (hOuter:∀t≥H,∀θ:ℝ,Q (directPhysicalStrip hd a (t,θ))=directPhysicalStrip hd b (t,θ)):
    ∀t∈Icc (0:ℝ) 1,Q (directPhysicalRankCap hd a x y A B h t)=directPhysicalRankCap hd b x' y' A B h t:=by
  intro t ht
  by_cases ht₀:t=0
  · simpa[directPhysicalRankCap,directLandedPhysicalRay,ht₀] using hA 0 le_rfl
  by_cases ht₁:t=1
  · simpa[directPhysicalRankCap,directLandedPhysicalRay,ht₁] using hB 0 le_rfl
  have ht':t∈Ioo (0:ℝ) 1:=⟨lt_of_le_of_ne ht.1 (Ne.symm ht₀),lt_of_le_of_ne ht.2 ht₁⟩
  by_cases hL:t≤1/3
  · obtain ⟨hP,hθ⟩:=directCap_beg A B hL
    have hG:0<h*t:=mul_pos hh ht'.1
    simpa[directPhysicalRankCap,directLandedPhysicalRay,ht₀,ht₁,hP,hθ,hG.ne'] using hA (h*t) hG.le
  by_cases hR:2/3≤t
  · obtain ⟨hP,hθ⟩:=directCap_end A B hR
    have hG:0<h*(1-t):=mul_pos hh (sub_pos.2 ht'.2)
    simpa[directPhysicalRankCap,directLandedPhysicalRay,ht₀,ht₁,hP,hθ,hG.ne'] using hB (h*(1-t)) hG.le
  have hPot:(1/3:ℝ)≤directCapPotential t:=by
    unfold directCapPotential
    exact le_min (by norm_num) (le_min (le_of_not_ge hL) (by linarith[le_of_not_ge hR]))
  have hT:H≤h*directCapPotential t:=hH.trans
    (show h/3≤h*directCapPotential t by nlinarith[mul_le_mul_of_nonneg_left hPot hh.le])
  simpa[directPhysicalRankCap,ht₀,ht₁] using hOuter _ hT (directCapAngle A B t)

/-- The actual forward iterate of every completed physical cap
is the exact cap at the multiplied height and multiplied real
angles. This is a literal equality, not a homotopy class. -/
theorem actual_direct_physical_rank_cap_forward {d:ℕ}(hd:2≤d){c x y:ℂ}
    (hc:c∈multibrotSet d){A B h:ℝ}(hh:0<h)(i:ℕ):
    ∀t∈Icc (0:ℝ) 1,(criticalIter d c)^[i] (directPhysicalRankCap hd c x y A B h t)=
      directPhysicalRankCap hd c ((criticalIter d c)^[i] x) ((criticalIter d c)^[i] y)
        ((d:ℝ)^i*A) ((d:ℝ)^i*B) ((d:ℝ)^i*h) t:=by
  intro t ht
  by_cases h₀:t=0
  · simp[directPhysicalRankCap,h₀]
  by_cases h₁:t=1
  · simp[directPhysicalRankCap,h₀,h₁]
  have hP:0<h*directCapPotential t:=mul_pos hh
    (directCapPotential_mem ⟨lt_of_le_of_ne ht.1 (Ne.symm h₀),lt_of_le_of_ne ht.2 h₁⟩).1
  rw[show directPhysicalRankCap hd c x y A B h t=
      directPhysicalStrip hd c (h*directCapPotential t,directCapAngle A B t) by simp[directPhysicalRankCap,h₀,h₁],
    directPhysicalStrip_iterate hd hc hP i]
  simp only[directPhysicalRankCap,h₀,h₁,if_false]
  congr 1
  apply Prod.ext
  · ring
  · unfold directCapAngle
    ring


local notation "I₁"=>Icc (0:ℝ) 1
local notation "I₀"=>Ico (0:ℝ) 1
theorem actual_direct_rank_cap_height_class {d:ℕ}(hd:2≤d){c x y:ℂ}
    (hc:c∈multibrotSet d){A B h₀ h₁:ℝ}(hA:A∈landingAngles d hd c x)
    (hB:B∈landingAngles d hd c y)(hh₀:0<h₀)(hh₁:0<h₁)
    {Z:Set ℂ}(hZ:Z⊆filledJuliaSet d c)(hx:x∉Z)(hy:y∉Z):
    Lnd Zᶜ (directPhysicalRankCap hd c x y A B h₀) (directPhysicalRankCap hd c x y A B h₁):=by
  obtain ⟨G,Gc,G0,G1,Gf,Gm⟩:=actual_direct_physical_rank_cap_height_homotopy hd hc hA hB hh₀ hh₁ hZ hx hy
  refine ⟨G,Gc,fun z hz=>Gm z ⟨hz.1,landed_sub hz.2⟩,fun t ht=>⟨G0 t ht,G1 t ht⟩,?_⟩
  intro s hs
  simpa[directPhysicalRankCap] using Gf s hs

theorem actual_direct_finite_postcritical_complement_transport {d N:ℕ}{a b:ℂ}(Q:ℂ≃ₜℂ)
    (hMk:∀k∈Icc (1:ℕ) N,Q (criticalOrbit d a k)=criticalOrbit d b k):
    MapsTo Q (finitePostcritical d a N)ᶜ (finitePostcritical d b N)ᶜ:=by
  intro z hz h
  obtain ⟨k,hk,he⟩:=h
  exact hz ⟨k,hk,Q.injective ((hMk k hk).trans he)⟩

theorem actual_paired_direct_physical_rank_cap_class {d:ℕ}(hd:2≤d)
    {a b x y x' y':ℂ}(ha:a∈multibrotSet d)(hb:b∈multibrotSet d)
    {A B h₀ h₁ H:ℝ}(hh₀:0<h₀)(hh₁:0<h₁)
    (hA:A∈landingAngles d hd a x)(hB:B∈landingAngles d hd a y)
    (hA':A∈landingAngles d hd b x')(hB':B∈landingAngles d hd b y')
    {Z Z':Set ℂ}(hZ:Z⊆filledJuliaSet d a)(hZ':Z'⊆filledJuliaSet d b)
    (hx:x∉Z)(hy:y∉Z)(hx':x'∉Z')(hy':y'∉Z')
    (Q:ℂ≃ₜℂ)(hMap:MapsTo Q Zᶜ Z'ᶜ)
    (hRayA:∀t≥0,Q (directLandedPhysicalRay hd a x A t)=directLandedPhysicalRay hd b x' A t)
    (hRayB:∀t≥0,Q (directLandedPhysicalRay hd a y B t)=directLandedPhysicalRay hd b y' B t)
    (hOuter:∀t≥H,∀θ:ℝ,Q (directPhysicalStrip hd a (t,θ))=directPhysicalStrip hd b (t,θ)):
    Lnd Z'ᶜ (Q∘directPhysicalRankCap hd a x y A B h₀) (directPhysicalRankCap hd b x' y' A B h₁):=by
  let h:=3*(max H 0+1)
  have hh:0<h:=by dsimp[h];have:=le_max_right H 0;linarith
  have hH:H≤h/3:=by dsimp[h];have:=le_max_left H 0;linarith
  have S:=
    (actual_direct_rank_cap_height_class hd ha hA hB hh₀ hh hZ hx hy).comp Q.continuous hMap
  have T:=actual_direct_rank_cap_height_class hd hb hA' hB' hh hh₁ hZ' hx' hy'
  have hEq:=actual_direct_physical_rank_cap_high_alignment hd hh hH hRayA hRayB hOuter
  exact S.trans (T.congr (fun t ht=>(hEq t ht).symm) (fun t ht=>rfl))

/-- The true finite orbit prefix is enough for Cmp; preperiodic
rank endpoints are proved safe using their genuine exact return. -/
theorem actual_paired_direct_finite_rank_cap_class {d N:ℕ}(hd:2≤d)
    {a b x y x' y':ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    {A B h₀ h₁ H:ℝ}(hh₀:0<h₀)(hh₁:0<h₁)
    (hA:A∈landingAngles d hd a x)(hB:B∈landingAngles d hd a y)
    (hA':A∈landingAngles d hd b x')(hB':B∈landingAngles d hd b y')
    (hx:x∉positivePostcritical d a)(hy:y∉positivePostcritical d a)
    (hx':x'∉positivePostcritical d b)(hy':y'∉positivePostcritical d b)
    (Q:ℂ≃ₜℂ)(hMk:∀k∈Icc (1:ℕ) N,Q (criticalOrbit d a k)=criticalOrbit d b k)
    (hRayA:∀t≥0,Q (directLandedPhysicalRay hd a x A t)=directLandedPhysicalRay hd b x' A t)
    (hRayB:∀t≥0,Q (directLandedPhysicalRay hd a y B t)=directLandedPhysicalRay hd b y' B t)
    (hOuter:∀t≥H,∀θ:ℝ,Q (directPhysicalStrip hd a (t,θ))=directPhysicalStrip hd b (t,θ)):
    Lnd (finitePostcritical d b N)ᶜ (Q∘directPhysicalRankCap hd a x y A B h₀)
      (directPhysicalRankCap hd b x' y' A B h₁):=
  actual_paired_direct_physical_rank_cap_class hd ha.1 hb.1 hh₀ hh₁ hA hB hA' hB'
    ((finitePostcritical_subset_positive d a N).trans (actual_positive_postcritical_in_filled hd ha.1))
    ((finitePostcritical_subset_positive d b N).trans (actual_positive_postcritical_in_filled hd hb.1))
    (fun e=>hx (finitePostcritical_subset_positive d a N e))
    (fun e=>hy (finitePostcritical_subset_positive d a N e))
    (fun e=>hx' (finitePostcritical_subset_positive d b N e))
    (fun e=>hy' (finitePostcritical_subset_positive d b N e))
    Q (actual_direct_finite_postcritical_complement_transport Q hMk) hRayA hRayB hOuter


end GeneralMultibrot.ActualNormalizedFilledEnd
