import OMAStatements.S_mo_184230
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_184230.main := by
  intro Γ hΓ F
  letI := F.oneComplex.topX
  letI := F.topY
  haveI := F.oneComplex.connected_of_graph_connected hΓ
  have hc : IsConnected (Set.range F.embed) := isConnected_range F.continuous_embed
  have h2 := hc.closure
  rw [F.dense_embed.closure_eq] at h2
  exact connectedSpace_iff_univ.mpr h2
