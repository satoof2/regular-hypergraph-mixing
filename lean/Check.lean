import RHM.Basic
#print axioms RHM.tv_self
#print axioms RHM.laplacian_zero
#check RHM.State
#check RHM.Proposal
#check RHM.AsymptoticFamily
#print axioms RHM.gap
#print axioms RHM.mean
#print axioms RHM.inner
#print axioms RHM.tv
#print axioms RHM.laplacian
#print axioms RHM.State
#print axioms RHM.Proposal
example : (RHM.Parameters.mk 4 2 1).D = 3 := by decide
example : (RHM.Parameters.mk 4 2 1).q = 1 := by decide
example : (RHM.Parameters.mk 4 2 1).N = 4 := by decide
