/- Exact transfer between the proper-end Lnd notation and true
topological based path homotopy in a whole one-hole Jordan host.
This allows exterior ordinary-log comparisons to be reflected into
the actual characteristic Jordan host. No claim about a region
with two or more removed bushes. -/
module
public import GeneralMultibrot.ActualB13SameDiskCapClass
public import GeneralMultibrot.CanonicalActualPiOne
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function unitInterval
open GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.CanonicalFullContinuum
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2400000
local notation "I₁"=>Icc (0:ℝ) 1

def fullPathSubtype {O:Set ℂ}{a b:ℂ}{g:ℝ→ℂ}
    (G:FullPath O a b g)(ha:a∈O)(hb:b∈O):Path (⟨a,ha⟩:O) ⟨b,hb⟩ where
  toFun t:=⟨g t,G.2.1 t.2⟩
  continuous_toFun:=Continuous.subtype_mk
    (G.1.comp_continuous continuous_subtype_val Subtype.property) _
  source':=Subtype.ext G.2.2.1
  target':=Subtype.ext G.2.2.2

theorem actual_full_lnd_path_homotopic {O:Set ℂ}{a b:ℂ}{g h:ℝ→ℂ}
    (G:FullPath O a b g)(H:FullPath O a b h)(ha:a∈O)(hb:b∈O)
    (S:Lnd O g h):
    (fullPathSubtype G ha hb).Homotopic (fullPathSubtype H ha hb):=by
  obtain ⟨F,hFc,hFm,hFe,hFf⟩:=S.full_square (G.2.2.2.symm ▸ hb)
  let f:I×I→O:=fun t=>⟨F (t.1,t.2),hFm ⟨t.1.2,t.2.2⟩⟩
  have hf:Continuous f:=Continuous.subtype_mk
    (hFc.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
      (fun q=>⟨q.1.2,q.2.2⟩)) _
  refine ⟨⟨⟨⟨f,hf⟩,?_,?_⟩,?_⟩⟩
  · intro t;exact Subtype.ext (hFe _ t.2).1
  · intro t;exact Subtype.ext (hFe _ t.2).2
  · intro s t ht
    rcases ht with ht|ht
    · subst t;exact Subtype.ext (hFf _ s.2).1
    · subst t;exact Subtype.ext (hFf _ s.2).2

def clampUnitInterval (t:ℝ):I:=⟨min 1 (max 0 t),by
  constructor
  · exact le_min zero_le_one (le_max_left _ _)
  · exact min_le_left _ _⟩

theorem clampUnitInterval_continuous:Continuous clampUnitInterval:=
  Continuous.subtype_mk (continuous_const.min (continuous_const.max continuous_id)) _

theorem clampUnitInterval_eq (t:ℝ)(ht:t∈I₁):
    clampUnitInterval t=⟨t,ht⟩:=by
  apply Subtype.ext
  change min 1 (max 0 t)=t
  rw[max_eq_right ht.1,min_eq_right ht.2]

theorem actual_path_homotopic_full_lnd {O:Set ℂ}{a b:ℂ}{g h:ℝ→ℂ}
    (G:FullPath O a b g)(H:FullPath O a b h)(ha:a∈O)(hb:b∈O)
    (S:(fullPathSubtype G ha hb).Homotopic (fullPathSubtype H ha hb)):
    Lnd O g h:=by
  obtain ⟨F⟩:=S
  let f:ℝ×ℝ→ℂ:=fun t=>(F (clampUnitInterval t.1,clampUnitInterval t.2):O)
  have hf:Continuous f:=continuous_subtype_val.comp (F.continuous.comp
    ((clampUnitInterval_continuous.comp continuous_fst).prodMk
      (clampUnitInterval_continuous.comp continuous_snd)))
  refine ⟨f,hf.continuousOn,fun t _=>(F (clampUnitInterval t.1,clampUnitInterval t.2)).2,?_,?_⟩
  · intro t ht
    have h0:clampUnitInterval 0=0:=clampUnitInterval_eq 0 (by norm_num)
    have h1:clampUnitInterval 1=1:=clampUnitInterval_eq 1 (by norm_num)
    simp only[f,h0,h1,clampUnitInterval_eq t ht]
    exact ⟨congrArg Subtype.val (F.apply_zero ⟨t,ht⟩),congrArg Subtype.val (F.apply_one ⟨t,ht⟩)⟩
  · intro s hs
    have h0:clampUnitInterval 0=0:=clampUnitInterval_eq 0 (by norm_num)
    have h1:clampUnitInterval 1=1:=clampUnitInterval_eq 1 (by norm_num)
    simp only[f,h0,h1]
    exact ⟨(congrArg Subtype.val (F.source (clampUnitInterval s))).trans G.2.2.1.symm,
      (congrArg Subtype.val (F.target (clampUnitInterval s))).trans G.2.2.2.symm⟩


/-- Reflect an exact based ambient class into the common true
one-bush host. Applying this to an ambient ordinary log homotopy
requires matching actual based integer deck endpoints, not winding
around the other excluded bushes. -/
theorem actual_single_bush_lnd_reflect {U V K O:Set ℂ}
    (hU:IsOpen U)(hUs:IsSimplyConnected U)(hUb:Bornology.IsBounded U)
    (hV:IsOpen V)(hVs:IsSimplyConnected V)(hVb:Bornology.IsBounded V)
    (hUV:U⊆V)
    (hK:IsCompact K)(hKc:IsPreconnected K)(hKf:IsPreconnected Kᶜ)
    (hKn:K.Nontrivial)(hKU:K⊆U)
    (hO:IsOpen O)(hKO:K⊆O)(hOU:O⊆U)
    {a:ℂ}{g h:ℝ→ℂ}
    (G:FullPath ((U\K)) a a g)(H:FullPath ((U\K)) a a h)
    (S:Lnd ((V\K)) g h):
    Lnd ((U\K)) g h:=by
  have hSub:(U\K)⊆(V\K):=fun _ z=>⟨hUV z.1,z.2⟩
  have ha:a∈(U\K):=G.2.2.1 ▸ G.2.1 (by norm_num : (0:ℝ)∈I₁)
  let Jm:MapsTo id ((U\K)) ((V\K)):=hSub
  have G':FullPath ((V\K)) a a g:=⟨G.1,G.2.1.mono_right hSub,G.2.2⟩
  have H':FullPath ((V\K)) a a h:=⟨H.1,H.2.1.mono_right hSub,H.2.2⟩
  have hJ:Continuous Jm.restrict:=continuous_subtype_val.subtype_mk _
  let α:=fullPathSubtype G ha ha
  let β:=fullPathSubtype H ha ha
  have hα:α.map hJ=fullPathSubtype G' (hSub ha) (hSub ha):=by
    ext t;rfl
  have hβ:β.map hJ=fullPathSubtype H' (hSub ha) (hSub ha):=by
    ext t;rfl
  have hClass:=actual_full_lnd_path_homotopic G' H' (hSub ha) (hSub ha) S
  have hMap: (α.map hJ).Homotopic (β.map hJ):=by rw[hα,hβ];exact hClass
  have hReflect:=actual_common_bush_pi_one_reflection hU hUs hUb hV hVs hVb
    hK hKc hKf hKn hKU (hKU.trans hUV) (C:=K) subset_rfl
    hO hKO hOU (hOU.trans hUV) Jm continuousOn_id (fun _ _=>rfl)
  exact actual_path_homotopic_full_lnd G H ha ha
    (hReflect hJ ⟨a,ha⟩ α β hMap)


end GeneralMultibrot.ActualNormalizedFilledEnd
